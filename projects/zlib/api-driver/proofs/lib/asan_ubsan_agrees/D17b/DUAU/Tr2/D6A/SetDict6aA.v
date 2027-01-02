(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                              1 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(*                  , the BOTH (ASan + UBSan) edition, on       's converter twin          of the ASan text (imports moved to
   the Both tree). TWO changes of mine: (1) the frame numbers are the BOTH function's (both-patched.dis e786d02d, deflateSetDictionary
          , l.96549: frame 288, the body's slots 0 .. 183, the saved registers at 184 .. 287); (2) the SPLIT ruled by           
   (         ): the fill_window call sd_fw and the hypotheses only it used (Hwrap0, HUB, AMEMCPY, AMEMSET, ADLERF, CRCF, HINP)
   live in Both/D6A/SetDict6aAfw.v, and this text no longer Requires FillWinF6aG. *)
(*              (ASan deflate, deflateSetDictionary part 2,                            ): deflateSetDictionary's window
   fills and insert loop on the dsl ASan image (D6A, mstepsF over s6a_segs), part A: the twin of        's
   D6U/SetDict6uA, in the footprint form. The representation SRI between fill_window calls, and the call itself
   (       's FillWinF6aG.fill_window_correctA, its Section hypotheses rebuilt at each call from the first call's). What
   differs from U: setdict's ASan body spills to its own frame (zlib 1.4: slots 8 .. 40 and 88 .. 184; 1.3.1: 0 .. 32 and 72 .. 168; above
   fill_window's stack window), so SRI lets those bytes change too (LFF); fill_window_correctA also takes the shadow facts SHW, the bands
   FWAM and the footprint FWF, which a later call gets from the first call's (SHW_agree; FWAM and FWF by CSTL). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem TreeMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWin6aA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_SetDict6aA () := KReplay.lz_vm "#$3EI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I!uf=Z!sD/!tt23nat00C>!tqZ4D17b4DUAU3Tr23D6A:SetDict6aA3FXG2SD3SRI!t/~SD2SCC9!t-Z2E18DSLayout;dsl_scalarsC<!u#l6Segs6a8s6a_segs!zX>Z!z3I1C8!tlZ7CatExec6wbytes!vU_:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3addC4ELinuxProcessSemantics?!s<26BvBase=Z_to_le_!tr$!zy25Logic2eq00C!|gk6ZIface3arrC!}cx9ds_window!t-y7ds_prev!t+}head!#4wx5cstrm!x<n!u24strm!{P_6MemRel;sub_franges!#6/~D3LFF!|^<6of_nat!sF<2le!#3g?1!#6%g8dsl_SIZE!#3H_FillWinMem5fp_sp!#6sm!t&'6aA6FW_STK!#3N73and00!#4k<pow!uXj4fp_S!srnW!xp>t!xRip!#4b&!v=<mul!#6/}_size!ywnPV!v6h6p!#6j$!tgmHD!tgkhead!wXy<ds_hash!w[o7fp!#7Cc!ut/!srdZ!{a'z!#55tIN!tih5zp_in!#A1r7arr_len!yRy8cs_input!t,m!vz'!u:$wf_wsr!wrnwf!tx}hsr!t'y5wf_ni!x0y:cs_next!z9o!u34a!u3z;cs_avail!u4|8wf_inlen!#@Px:!#@P$_val!#FFe@!s7$_out_!#Ol$K!#Us:4list02!#V;;4prod!#Ya-!sF81!t-B1!uJf>!uJ,refl!#@@24Znat5Nat2Z9is_nonneg!#@e;>pow_po!sN'!#Dg74True!#Dh=:pow!sf&K!#Qw:1!vw<:comparison!t2>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!vv$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2K!#\u?!sEB1!u2N!vy=!z2%!u~76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vmC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!w88!t|35!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!z/=!v>%!uvG3!sj<!#g#&2!tWE3!x6<8B!t7&!sH6!{c-CZ!sT$Checker_sou!xk?bool!#7]>!sF$1!t@A=!t@0C!{[<4findC!#5Y68eq_ind_r!v>E7C!w'<length!#d?cD!sn%_!#bY/!#<[f!#[{,_here!szf9!#;3'!vv83not!v-]StoreOk<!#>Y$_grows!#H$i9apart_get!swj:fw_regions!#BWx8FW_FRAME!t,oReadBufK6a8RB_STK6A!v-j8fp_!w&$!}E6;ZifyClasses;rew_iff_rev!yY3Peano2l!siC5mkre!#BF>6inj_lt!#7RH5!#Nzj!ut&!uI'5Lists7ListDef3nth!#f7~D=SRI_transport!~Hf:in!#3C&!#:%E6!sJF2!#p]8or!#xr3!s@%5False00!uCf5cells!#W`wget!xG~SD;szst_keep_W!v$fAdisj!#8d'cons!#;ID5!#:'f!tF0ni!#P\_!#{}0!#gP$A!wL~SD<!wL,!#fIi9dsl_prev!u/~!u/1!#fii!u/$head!#91_!#b3';z!$%0,!|W~!|W/Z!u0h9zsl!#b:%!x0~!x0/IN".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Notation zstR := (zst s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc) (only parsing).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section SD.
(* the memory, the frame's sp (setdict's, after its 288-byte prologue on the both image: both-patched.dis l.96550; the ASan 1.4 frame is 304) and the state at the first fill_window call *)
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state).
Variable ROM : (word -> option byte) -> Prop.
Variable RNG : footprint.
Hypothesis HFW : fw_pre s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc FW_STK mem S sp p zp ds.
Hypothesis HF : FWF RNG S sp p zp ds.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6a ROM.
Hypothesis HSHW : SHW S p zp ds sp mem.
Hypothesis HAM : FWAM S p zp ds sp.

Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation LFW := (FillWin6aA.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LFW x -> IMG6A_LO <= x < IMG6A_HI -> False.
(** fill_window's write set and the frame slots setdict's body writes. zlib 1.4 (a14.dis, deflateSetDictionary
           , frame 304): 8 .. 40 and 88 .. 184 (0, 48 .. 80 and 192, saved by the head, stay). BOTH (both-patched.dis,
    deflateSetDictionary        , frame 288): after the first fill_window call (       ) the body stores to the slots 40, 64, 152
    (l.96823-     ), 144 (l.96842), 8 (l.96847), 128 (l.96848), 136 (l.96857), 0 (l.96859), 120 (l.96861), 24 (l.96864) and 16
    (l.96867), and to no other slot; 32, 48, 56, 72 .. 112 and 160 .. 176, written by the head, stay. ASan 1.3.1: 0 .. 32 and
    72 .. 168 *)
Definition LFF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges := (sp, 32) :: (sp + 40, 8) :: (sp + 64, 8) :: (sp + 120, 40) :: LFW.
Hypothesis HFRimg : forall x, sp <= x < sp + 184 -> IMG6A_LO <= x < IMG6A_HI -> False.

(** what stays put across setdict's fills and inserts (FillWin6aA.CSTL at the first call's state) *)
Definition SC (s : deflate_state) : Prop := FillWin6aA.CSTL ds s.

(** the representation between the calls: the state's cells, only LFF changed since [mem] *)
Definition SRI (m : word -> option byte) (s : deflate_state) : Prop :=
  zstR m S p zp s /\ agree_out LFF mem m /\ (forall x, mem x <> None -> m x <> None) /\ ROM m.

Lemma SRI_init : SRI mem ds.
Proof.
  split; [exact (fp_zst _ _ _ _ _ _ _ _ _ _ _ HFW)|]. split; [apply agree_out_refl|].
  split; [intros x Hx; exact Hx | exact HROM].
Qed.

Lemma SC_init : SC ds.
Proof.
  pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as W.
  unfold SC, FillWin6aA.CSTL. split; [exact (wf_wl _ _ _ W)|]. split; [exact (wf_pl _ _ _ W)|].
  split; [exact (wf_hl _ _ _ W)|]. repeat split; reflexivity.
Qed.

Lemma in_LFF_l : forall x, in_franges LFW x -> in_franges LFF x.
Proof. intros x Hx. unfold LFF. cbn [in_franges]. right. right. right. right. exact Hx. Qed.

(** LFF lies in LowMem / HighMem, outside the image *)
Lemma LFF_band : forall x, in_franges LFF x -> x < SHB \/ HIGHMEM_LO <= x.
Proof.
  intros x Hx. pose proof HAM as (A1 & A2 & A3 & A4 & A5 & _ & A7 & A8).
  unfold LFF, FillWin6aA.LF in Hx. cbn [in_franges] in Hx.
  (* both: FW_STK is a sum of named frames (FillWin6aA l.56), so its value comes by FW_STK_val, not by unfolding *)
  pose proof FW_STK_val as HSTK.
  unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE, zsl_SIZE in *. lia.
Qed.
Lemma LFF_img : forall x, in_franges LFF x -> ~ (IMG6A_LO <= x < IMG6A_HI).
Proof.
  intros x Hx Hi. unfold LFF in Hx. cbn [in_franges] in Hx. destruct Hx as [Hx|[Hx|[Hx|[Hx|Hx]]]].
  - exact (HFRimg x ltac:(lia) Hi).
  - exact (HFRimg x ltac:(lia) Hi).
  - exact (HFRimg x ltac:(lia) Hi).
  - exact (HFRimg x ltac:(lia) Hi).
  - exact (HLFimg x Hx Hi).
Qed.

(** fill_window's bands, footprint and shadow facts at a later state of the walk, from the first call's *)
Lemma FWAM_of : forall s, SC s -> FWAM S p zp s sp.
Proof.
  intros s HC. pose proof HC as (Cwl & Cpl & Chl & Cin & Cwr & Cws & Chs).
  unfold FWAM in *. rewrite Cws, Chs, Cin. exact HAM.
Qed.

Lemma FWF_of : forall s, SC s -> FWF RNG S sp p zp s.
Proof.
  intros s HC. pose proof HC as (Cwl & Cpl & Chl & Cin & Cwr & Cws & Chs).
  unfold FWF in *. rewrite Cws, Chs, Cin. exact HF.
Qed.

Lemma SHW_of : forall m s, SRI m s -> SC s -> SHW S p zp s sp m.
Proof.
  intros m s (Hz & Hag & Hgr & Hrom) HC. pose proof HC as (Cwl & Cpl & Chl & Cin & Cwr & Cws & Chs).
  pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as W.
  assert (E : SHW S p zp s sp mem) by (unfold SHW in *; rewrite Cws, Chs, Cin; exact HSHW).
  eapply (SHW_agree S p zp s sp LFF mem m E (FWAM_of s HC)); [rewrite Cws; pose proof (wf_wsr _ _ _ W); lia
                                                          | rewrite Chs; pose proof (wf_hsr _ _ _ W); lia
                                                          | exact Hag | exact LFF_band | exact LFF_img].
Qed.

(** the shadow facts at the first call's sizes, on any memory SRI relates to mem *)
Lemma SHW_SRI : forall m s, SRI m s -> SHW S p zp ds sp m.
Proof.
  intros m s (_ & Hag & _). pose proof (fp_wf _ _ _ _ _ _ _ _ _ _ _ HFW) as W.
  pose proof (wf_wsr _ _ _ W). pose proof (wf_hsr _ _ _ W).
  exact (SHW_agree S p zp ds sp LFF mem m HSHW HAM ltac:(lia) ltac:(lia) Hag LFF_band LFF_img).
Qed.

(** fill_window's precondition at a later state, from the first call's *)
Lemma fw_pre_of : forall m s, SRI m s -> SC s -> fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD ->
  fw_pre s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc FW_STK m S sp p zp s.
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

(* ===================================================================== *)
(** ** SRI across the loop's own writes (U's SRI_transport / SRI_upd*, over LFF), and the frame *)

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
(* both: FW_STK unfolds to a sum of named frames (FillWin6aA l.56), not to a numeral; FW_STK_val, unfolded with the
   rest, gives lia that sum's value (4464) *)
Local Ltac open_fw := open_fwpre HFW; pose proof FW_STK_val; unfold FW_STK in *.
Local Ltac apart i j := apart_of HFW i j.
Local Ltac in_LF := unfold LFF, FillWin6aA.LF, FW_STK; repeat first [ apply sub_franges_here; cbn; lia | apply sub_franges_later ].

(** the regions the state's cells live in; setdict's frame lies apart from them and below 2^47 *)
Definition RGS : franges := [(S, dsl_SIZE); (W, 2 * ws); (PV, 2 * ws); (HD, 2 * hs); (strm, zsl_SIZE); (INP, ILEN)].
Hypothesis HFRap : disj_franges RGS sp 184.
Hypothesis HFRb : sp + 288 <= 2 ^ 47.

Lemma SRI_transport : forall m m' s s' (G : franges),
  SRI m s -> agree_out G m m' -> (forall x, in_franges G x -> in_franges LFF x) ->
  (forall x, m x <> None -> m' x <> None) ->
  dsl_scalars s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc m' S p s' ->
  dsl_windowA s6a_segs m' p s' -> dsl_prevA s6a_segs m' p s' -> dsl_headA s6a_segs m' p s' ->
  zsl_scalars s6a_segs m' strm zp S (ds_strm s') -> zsl_input s6a_segs m' zp (ds_strm s') ->
  SRI m' s'.
Proof.
  intros m m' s s' G (Hz & Hag & Hgr & Hrom) HagG HGLF Hgr' Hsc' Hw' Hp' Hh' Hzs' Hin'.
  split; [unfold zst; split; [exact Hsc'|]; split; [exact Hw'|]; split; [exact Hp'|]; split; [exact Hh'|];
          split; [exact Hzs'|exact Hin']|].
  split; [intros x Hx; rewrite (HagG x) by (intros HG; exact (Hx (HGLF _ HG))); exact (Hag x Hx)|].
  split; [intros x Hx; apply Hgr', Hgr, Hx|].
  apply (proj1 ROM_local m m' Hrom). intros x Hx. apply HagG. intros HG. exact (LFF_img _ (HGLF _ HG) Hx).
Qed.

Lemma szst_keep_S : forall m m' s G, SRI m s -> agree_out G m m' -> disj_franges G S dsl_SIZE ->
  dsl_scalars s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc m' S p s.
Proof.
  intros m m' s G (Hz & _) Hag Hd. open_fw.
  eapply (dsl_scalars_agree s6a_segs _ _ _ G); [exact (proj1 Hz) | exact Hag | exact Hd | lia | unfold dsl_SIZE; lia].
Qed.

Lemma szst_keep_W : forall m m' s G, SRI m s -> SC s -> agree_out G m m' -> disj_franges G W (2 * ws) ->
  dsl_windowA s6a_segs m' p s.
Proof.
  intros m m' s G (Hz & _) (Hl & _) Hag Hd. open_fw.
  destruct Hz as (_ & Hw & _). unfold dsl_windowA in *. rewrite Hl in Hw |- *.
  eapply (cells_agree_out s6a_segs G); [exact Hag | | cbn; lia | lia | lia | exact Hw].
  replace (1 * (2 * ws)) with (2 * ws) by lia. exact Hd.
Qed.

Lemma szst_keep_PV : forall m m' s G, SRI m s -> SC s -> agree_out G m m' -> disj_franges G PV (2 * ws) ->
  dsl_prevA s6a_segs m' p s.
Proof.
  intros m m' s G (Hz & _) (_ & Hl & _) Hag Hd. open_fw.
  destruct Hz as (_ & _ & Hpv & _). unfold dsl_prevA in *. rewrite Hl in Hpv |- *.
  eapply (cells_agree_out s6a_segs G); [exact Hag | exact Hd | cbn; lia | lia | lia | exact Hpv].
Qed.

Lemma szst_keep_HD : forall m m' s G, SRI m s -> SC s -> agree_out G m m' -> disj_franges G HD (2 * hs) ->
  dsl_headA s6a_segs m' p s.
Proof.
  intros m m' s G (Hz & _) (_ & _ & Hl & _) Hag Hd. open_fw.
  destruct Hz as (_ & _ & _ & Hh & _). unfold dsl_headA in *. rewrite Hl in Hh |- *.
  eapply (cells_agree_out s6a_segs G); [exact Hag | exact Hd | cbn; lia | lia | lia | exact Hh].
Qed.

Lemma szst_keep_Z : forall m m' s G, SRI m s -> agree_out G m m' -> disj_franges G strm zsl_SIZE ->
  zsl_scalars s6a_segs m' strm zp S (ds_strm s).
Proof.
  intros m m' s G (Hz & _) Hag Hd. open_fw. destruct Hz as (_ & _ & _ & _ & Hzs & _).
  eapply (zsl_scalars_agree s6a_segs G); [exact Hzs | exact Hag | exact Hd | lia | unfold zsl_SIZE; lia].
Qed.

Lemma szst_keep_IN : forall m m' s G, SRI m s -> SC s -> agree_out G m m' -> disj_franges G INP ILEN ->
  zsl_input s6a_segs m' zp (ds_strm s).
Proof.
  intros m m' s G (Hz & _) (_ & _ & _ & Hinp & _) Hag Hd. open_fw. destruct Hz as (_ & _ & _ & _ & _ & Hin).
  unfold zsl_input in *. rewrite Hinp in Hin |- *.
  eapply (cells_agree_out s6a_segs G); [exact Hag | | cbn; lia | lia | lia | exact Hin].
  replace (1 * ILEN) with ILEN by lia. exact Hd.
Qed.

(** a store into one of the state's scalar fields fill_window also writes *)
Lemma SRI_updS : forall m s (off : Z) (w : nat) v s',
  SRI m s -> SC s ->
  dsl_scalars s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc (wbytes m (zw (S + off)) (Z_to_le_bytes w v)) S p s' ->
  ds_window s' = ds_window s -> ds_prev s' = ds_prev s -> ds_head s' = ds_head s -> ds_strm s' = ds_strm s ->
  sub_franges LFF (S + off) (Z.of_nat w) -> 0 <= off -> off + Z.of_nat w <= dsl_SIZE ->
  SRI (wbytes m (zw (S + off)) (Z_to_le_bytes w v)) s'.
Proof.
  ltac2:(KReplay.run1z (kr_t_SetDict6aA ()) [] "#$w>p%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1S18O1S19g002;Q10Q11Q!sJ':O1S1;pB1000g002]S1<g004CS1=g004aS1>Q1=Q!s<$5@S1?f5f4O2g006af5O1g008Ag009RS1@g00:mS1AQ!tt7;KS1B!s7'B!s%7!sA+!uC&CO1!s$3S1D!s;7EQ!tC7!su'DO1S1F!s\5G!s\:BQ!sT7Hg00<0S1If7g00=8S1Jg00>BS1Kp,1Sf5O2!v,$>_S1Lf4f3O2O3p,1Sp,1pf2O8g00?\S1Mg00@6S1Ng00AJS1Of3O1Q1Of7O1O3Q1MQ!sA$BjS1Pf4O1Q1Pf8!sA0DHS1Qf5O1Q1Qf9!sA&g00EfS1Rg00GDS1Sf6O1Q1Sf:O1O3g00HbS1Tg00J1Q!u#&:!x5$KRS1U!sl%g00L2S1Vg00LNS1Wf;O2Q1VQ1Kf<Q1Uf;O1!sY$LlS1X!s0$N:Q1@Q1EQ1GQ!v?$OGS1Yp,3mem!uq%2spp,1pp,2zpp,2dsp,3HFWO<g00PdS1Z!t/$Y!sO$!t<$!s0$g00Q?S1[!wg'!y#&\!s6$!yL2!sB&]!wn'^O1S1_O2S1`O2!tt$Q\!tt/Q!toJQ!tj&Wp,1SO2S1a!v&%p,1SQ1XO2Q!t/+Rh!t/Zg00T4S1bQ1Wg00TPS1cp,1pO1!w?'Q!s7'g00U^S1dQ1\g00V;S1e!ss$O1O2S1f!t\/W[!ue`g00XhS1g!tW3!s7&Q!t;1Z4!t;c[AS1h!t;3!s7&Q!ug'\MS1i!ug-j!tR/^0!tRc_?S1k!tR3k!w@+`KS1lO2S1m!tC,aY!tCcbfS1n!sI$!tD%b!tD$!s8'g00d1S1oQ1=g00eIQ!s~$!uv$!ux$p!ux/fhQ!x~+Q!vG+!s,$g00hE!tyWS1qO4!t~'!#5~-7!|x'rO1!tE,!vV&!tT,!#6Y7r!#6R0!s^$!u8$iR!u8<Q!tW23!sH/!tE&i!tE2!vE&!t%$jo!t%C!wW&lK!w'/S1t!se$ml!thIWg00oH!sh1u!xF&uQ1[Q!#4m%6O1S1vO2S1w!to%10j!toFKQ1tQ!sw%p!s\$2IQ1MQ1=Q1Y!w34!#<A-B!#>'%!s$43g013jg015>S1xg015^!su$=O2S1yg016>S1z!s9%!#9&&JO2S1{Q1UfIO1O4g016^S1|Q1yO1S1}O3S1~fLfLQ1{Q1LfIfHO2S20g017>Q1~fL!u1$8PS21fIO1!vW%!su'2S22g0195S23!vL$_O2S24!v`$WQ1\O2S25!sY'_!vy&W!{l$!#@P$S26!s/'7!sN'!s\$8g019]S29g01:9S2:!t,%f1O3pB0000i202HapB0120S2;Q28Q29!si'!t-+pB1!sF$<Q!to&vO2S2=Q!td,v!td,w!td,>!s/'?!t#&!tO&v!tO,!tI'@!tI1w!tI3A!tI'A!#Ar3!#;O$2B!s,%C!s,%DO2S2E!tp,2D!tp,!zQ$!sH%F!t{,G!s/'H!t{02D!t{5I!t{0!sk,!t{'Jf1g01:]S2Kg01;7g01;]!w\'O2Q25eS2LO1S2MQ2Gf4Q!s3%NQ2>f7!s3&OQ26p-0!zE'xg01<>S2Pg01<jS2Qg01=VS2RQ1=g01>?S2S!s1&hS2TQ2Tg01?GS2U!v-%VO2S2WQ!sV$Q!sQ$Q2TQ!sD$2S2X!s9'UO2S2YO3!|3$?fS2ZO2Q1|Q2PO1O3S2[g01@RS2\!s8$g01A2S2]!tG%APS2^Q1=f2O2S2_!uz$AnS2`Q1=O1O4S2ag01BLS2b!s8$g01BjS2cg01CNS2d!s;'D9S2eg01DXS2fQ2fg01E8S2gg01EXS2hQ!sQ&Q2eQ!sG$Q!sB$F<S2i!sB;`S2j!tt%GKS2k!vq$WO2S2lg01GnS2mg01HUS2n!sA$3O2S2o!~F$I8S2pO7g01IXS2q!t/7f4O6!sH$J<S2rQ2fO1Q2c!sP7Q!tp9Q!tk$Q2lQ2mQ!tQ&!{?&2S2sO4Q2pO7Q!t&+!skDg01J^S2t!s7$oQ2sO3S2u!sn&O8O8g01KA!sl,gO2S2vg01Kcf0f2Q!zv$LUS2wg01M5S2xO2Q1MQ!s6%Uf0f!{,$xO3dg01NA!vn%f1O3O4S2yi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!|m$4i254__x2!s4$5i264__p!sB%!{w/!#9s%f0O2!t[$!s4%!s0+Q1Kf2f!x6$z!}U-!}['4!s+$5!s+$6f0!#9`$!#F`$!#9I4!s+'2!#NW62{!#?w%fUp,1SfFfIO5i277__arith!uY$7i286__sat8!s6$8i29!s6%6!s6$9i2:!s6%4!s6$:i2;!s6%3!s6$;!s<'<!s<%5!s6$<!sb'=!s<%7!s6$=!t0'>4cstr!s4$>g01N`S2|Q1>fIQ1>!#<I&!#:|$KO2S2}Q1Uf0!#?@$!#=K'7O1S2~O2S30O2i2?1n!wO$?Q!#:f%22Q24Q27Q2;Q2<Q2=Q2?Q2@Q2AQ2EQ2HQ2IQ2J!#7b%2~O2!#78,~!#78'30!#7,'31!s/%!#7&0~!#7&2!#7#/!se,!#7#$Q2MQ31Q2NQ2GQ2OQ2>f:Q2LO1!#6Q0=Q2[Q!#4x%Q2]!s7$_f1Q!#4s$3O2S32O4S33Q!#4_%!~3<!#4A7Q!#3395O6!}xB!}m+k!s/${O2S34O3!~6%O>S35!s>$!#4t$\O2S36Q11Q1^O!}7$!~C%!#35,!#49V!tR%s!#4<&!#P~%2S37O3S38Q2mQ34!#4GP!sy%uQ!si%9!si$!u@$36Q18!u0,8O8Q2vQ2y!#3E$!#39$!#30$!#3$$!~x'@4__x!s:%@!~~4=Q1Zf3!{N%f0Q!}]+!#3#$2z!s8&!{m$2zf4O2!y^1!#306@!#36+aQ1UfWO1fX!|P$IfKO6!~I'A7!}E$10!s7$A!}F%!}b%!}~%!~2/!~$/!}v1B!~4%!s<%B!sr->g01OaS3:Q1:Q20O2S3;g01PA!#EN%3<O6Q!~J/TQ1xQ1yQ!#FT'!~K%JO1O4Q1}O3Q!~\,!vn%?g01QWQ!#Fq'Q1}!s3-!~[RM!}>$NQ2>!}D$6!wf'!#?=$!}9,a!|w,!y_@uQ2mQ!#:m'!yBG!t@'!x{%f!{/$=Q3=!x^$!xR+f0!#7j$O!sh%7!x#Y!wi%!vBk!vE5!#4>-!vE?!|p&9!vEN!|Y%!tI-!|+$3!#CX$3>Q3>!vO1!{{%f0Q1UfTO1!v\&3!v\eO7Q3;Q3<O6O9g01RkQ1~fLQ1IfLQ1JQ1{O1Q20O3S3?O3Q19g01T8S3@Q1MQ1;fNf0O1Q2rQ1:O1S3AO3O1S3Bg01TQQ1LfLfKO2S3CfO!st$!#;K$MO2O1S3Df1f0O5i2C2Hx!v/$Ci2D1!s1%DQ19Q3BQ!t8'Q1IfOQ3DQ3Cf1O4Q!t9%!#3D,Dg01U_S3Eg01W0Q1Kg01XBg01YaO2S3F!#W29O6S3G!#Ho&Q2V!}p,1WQ1WO4S3Hg01[@!#X//3F!#X/H3Ig01\PS3Jg01];S3K!t9-!#='%!#Vn&\O2S3Lg01]SS3MQ!#j4$3KQ1UQ1bg01^8S3N!se+!s]'2K!tz$A!#9+'O!u;$\!s?'!s|$PO<Q21fK!#Rm-K!sU%Q!|C[!#3Y2!#KB$!#3^Ik!u'2Rg01^ZS3SQ36!|TBQ3Lf0!{^f4Q3JQ3KQ2V!vr$!s%/VO1S3TO1S3UO1S3!s5$WO1S3X!wy&!#C8$]O1S3YO2S3ZQ!ww4Q3N!wO&3PQ3XQ3Y!wX&!sX%[!wX,!wI~!wI>36Q3S!wO&!ta%\!w?DZ!w?k!w<$3:Q1yQ3GO2S3]O2eO7g01_AS3^g01`NS3_Q1y!{V+3GQ3HO4S3`Q!s?&V!s:'O2Q3EQ!}|-3TQ3HQ3I!xP'!s=+!}$2A!#lL,3aO2S3b!x7:!}'23O!t2$a!xA'!sb$c!xA%L!|s/L!{E%d!xP~!xP=R!xP-!tp$e!xPDb!|ip3TQ!|A'3a!y|&f!w$9!vm%3c!|9&!|-'LO1Q!v\~!v\?eQ3SQ!{{Ff!{{m3TQ!{p&Q3^Q!{P+3T!{P=U!{P9U!{P54O1S3gO2S3h!{KMUQ3g!{K'!sb$i!w^%M!{K/M!{K%j!{K~!{KI!tp$k!wxDh!{KqU!{K,g!{K&l!{K:!vm$3i!{K2MO1Q!v\~!v\?k!{KJl!{KnU!{K9U!{K=V!{K9!#Aw2AQ2BO1S3mO2S3n!{KMVQ3m!{K'!sb$o!w^%N!{K/N!{K%p!{K~!{KI!tp$q!wxDn!{KqV!{K,m!{K&r!{K:!vm$3o!{K2NO1Q!v\~!v\?q!{KJr!{KnV!{K9!#@B=W!{K9W!#7p4CO1S3sO2S3t!{KMWQ3s!{K'!sb$u!w^%O!{K/O!{K%v!{K~!{KI!tp$w!wxDt!{KqW!{K,s!{K&x!{K:!vm$3u!{K2OO1Q!v\~!v\?w!{KJx!{KnW!{K9W!{K,g01`jfSQ1IfS!#UW,QO2S3yO1Q1LfPfOO2O3S3zfRfN!#^}23yQ1UfP!#^}'S3{fMf6!#sg$bU!sU3!t-&RO2S3|Q1UfQ!s`+f0O2fHf1Q21fR!{[/RO1O!#\%H!#ZL+!#_95!#iL$!s+%^Q1=f4O2f2Q!#w:+3}f1Q!#i^$~!#i^Ag01ccS40!x_9!#iz9!#`WD37!y5&S4!yeC7!}C$!#gn&!#hi%4O2S42!#io,S43g01dG!sp7O5!#h},43!#h8H!#^U$i2E4__x!s:%E!w=/g01dkS4!$/8&!#^n%45Q1bf2!#_$%3O2!$-t%eEO2!#tm&Kf1!sR%6f3!~B$f3Q1KQ46f4!sV%!#hW?E!#_`$ZO1f9f[!yz$8O5!|W-!|?A!#gy$>O!#vh$C!#]w$f5fKQ2|Q1NQ1O!zQ%Ng01ebS47Q1@Q1IfTQ1JQ3|!|7%QfP!|7$48!$<a'!#[L+!#8@&oQ1=f0O2S49g01fk!s5+:O7i2F1!$,W$Fg01hCfSQ3zfRQ!|a$Lf6g01ilS4;!}',Q1}!t:-fQ21!s<%!|I'PO1O2S4<!|LU=Q1xQ2PQ2Q!$%_/3UO2S4=!s:'WQ2XO3O3Q!$%S$!sX1!sM,!sa%TO2Q!$&/$Q!$&&0O3S4>!}_2!}C$!}d/5O2f3!}d,O4S4?!#t<B!}W;!#qRD37Q!#sn%Q2o!}K+@!#r5Gog01kA!sl$6Q2s!uV%A!~>0!#tAg42!~V&2BO2S4B!t}%!#t9'S4CQ!$&ad42!su+D!#34+!vvV!ux%!v|+4!|8$E!#;U'!ueFEQ!uZ'!wY-F!#u|$!#4lN!#4d$i2G4__x!s:%GS4GQ!{f24!$;{%f2Q2{O2!}\%H!#vD'1dQ1\f1O2!$&S$!#v?&f4f5O2S4I!#zK$4J!}C%!s;%K!s{,3!sg&4!sa%Kf5f6O2S4L!so'Q4Lf7O!$'>$4M!#w43!#5a=!s+$GS4N!#5j$XO1fY!$'V$!$>`+!#3:%f<fLfMO8!#6#Rg01kdS4O!#4'-O2O7O8Q1OfNO1fJO6g01m8Q1@Q3zp,1pfNO4e!#6N&P!#6N%Q!#6I$48!$J;,\Q2VQ49Q4:O7!#5d'nI!#5d2Q!#5_3g!#5_3!#5PI4GQ!vL@!t#&f;!vLYQ4O!$Lj0!vG%P!vG$IO6g0203!vG:Q!vG5h!vG?21B!vGE!sh+j!vGh!$G`+!t#&f:!vG^!tk,!vG'Q!vG$H!vG$2l!vG7RQ1S!vG%Rg024;!vI'!$N>%!#rW%1Sf0O6i2H1c!vM$Hg025L!vM0!vK6!sj&Q1l!vKR!#3S/!#:~+!#E3C!#:U]2s!#:U4!#:RH!#rQ,!$7Y-]!$7E,4!#@m%Q!t,$s!#:ih4E!$/f9!#:P[!#<S'!#:M`!u\$38!vcN38Q42!wC2!#:<ZQ!#:$71!#:$'!#9}'4PO2!#9|$!#9O&f4O2S4R!$1K+Wf4O2!#9p-4PO2Q4I!#9`+If6!#9`$!#9]N!~e4!|7&f9!~[$7!~[U!tp%mQ3y!ti+!#Pm+2!t/+O2O2eQ4O!}Q/O2!zH$1SfNO1fG!$1k%!~u175!~u%!~l$f0O4!~c+8D!#62D!$YK&Q1p!~f^!~i1!#F@[4@Q41!|<E!#D0D!#C[a!#Qm$!#CM+!#Bm\!#Be$!vJ44Q4HQ45O2Q4JQ!#Av'4RQ4LO2Q!#ANV!zu4p!xJ,f8!#:V]!y7-!#:W&!zL+O?i2I3AP!$2-$Ii2J3AP!v0%Ji2K3AP!vC%Ki2L3AP!#[H$Li2M2AP!s2$Mi2N3Hg!$EY$Ni2O3Hag!s3$OQ1?Q3?fGO2ei2P1H!s<$PQ1?Q1IfK!#Zs,IO2O1Q1LfHfGO2O3fF!sY$Q4Lil!t@%Qi2R4Lai!s4%Ri2S4Ln!s4&Si2T3Lhs!s3$Ti2U3Lw!s3%Ui2V3LIN!s3$Vi2W5Lstrm!s5$Wi2X3LHD!s3$Xi2Y3LPV!s3$Yi2Z2LW!s2$Zi2[2LS!s2$[i2\3Ls!$LM$\i2]3Ho!#TE$]i2^3Ho!$L-$^i2_4Hsub!s4$_i2`3Est!s3$`i2a2Eh!s2$ai2b2Ep!s2$bi2c2Ew!s2$ci2d4Hsc'!s4$di2e2H!#UM$ei2f3HRI!s3$fi2g2s!sK%gi2h1v!s1$hi2i1!so%ii2j3off!s3$ji2k1s!s1$ki2l1m!s1$lo").
Qed.

Local Ltac sri_field upd :=
  intros m s v HRI HK; pose proof HRI as (Hz & _); open_fw;
  eapply SRI_updS; [ exact HRI | exact HK
    | apply upd; [exact (proj1 Hz) | lia | unfold dsl_SIZE; lia]
    | reflexivity | reflexivity | reflexivity | reflexivity
    | in_LF | lia | unfold dsl_SIZE; cbn; lia ].

Lemma SRI_strstart : forall m s v, SRI m s -> SC s ->
  SRI (wbytes m (zw (S + 172)) (Z_to_le_bytes 4 v)) (set_strstart s v).
Proof. sri_field (dsl_upd_strstart s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.
Lemma SRI_lookahead : forall m s v, SRI m s -> SC s ->
  SRI (wbytes m (zw (S + 180)) (Z_to_le_bytes 4 v)) (set_lookahead s v).
Proof. sri_field (dsl_upd_lookahead s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.
Lemma SRI_ins_h : forall m s v, SRI m s -> SC s ->
  SRI (wbytes m (zw (S + 128)) (Z_to_le_bytes 4 v)) (set_ins_h s v).
Proof. sri_field (dsl_upd_ins_h s6a_segs AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc). Qed.

(** the head and prev arrays rewritten in place *)
Lemma SRI_updHD : forall m m' s h',
  SRI m s -> SC s ->
  agree_out [(HD, 2 * hs)] m m' -> (forall x, m x <> None -> m' x <> None) ->
  arr_len h' = hs -> cells s6a_segs m' HD 2 2 hs (arr_get h') ->
  SRI m' (set_head s h').
Proof.
  intros m m' s h' HRI HC Hag Hgr Hlen Hc. open_fw.
  apart 1%nat 4%nat. apart 2%nat 4%nat. apart 3%nat 4%nat. apart 4%nat 5%nat. apart 4%nat 6%nat.
  eapply (SRI_transport m m' s (set_head s h') [(HD, 2 * hs)] HRI Hag); try assumption.
  - intros x Hx. cbn in Hx. unfold LFF, FillWin6aA.LF. cbn [in_franges]. do 12 right. left. lia.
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
  arr_len pv' = ws -> cells s6a_segs m' PV 2 2 ws (arr_get pv') ->
  SRI m' (set_prev s pv').
Proof.
  intros m m' s pv' HRI HC Hag Hgr Hlen Hc. open_fw.
  apart 1%nat 3%nat. apart 2%nat 3%nat. apart 3%nat 4%nat. apart 3%nat 5%nat. apart 3%nat 6%nat.
  eapply (SRI_transport m m' s (set_prev s pv') [(PV, 2 * ws)] HRI Hag); try assumption.
  - intros x Hx. cbn in Hx. unfold LFF, FillWin6aA.LF. cbn [in_franges]. do 11 right. left. lia.
  - apply (szst_keep_S m _ s _ HRI Hag). apply disj_franges_cons; [unfold dsl_SIZE; lia | apply disj_franges_nil].
  - apply (szst_keep_W m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - unfold dsl_prevA. cbn [ds_prev set_prev]. rewrite Hlen. exact Hc.
  - apply (szst_keep_HD m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
  - apply (szst_keep_Z m _ s _ HRI Hag). apply disj_franges_cons; [unfold zsl_SIZE; lia | apply disj_franges_nil].
  - apply (szst_keep_IN m _ s _ HRI HC Hag). apply disj_franges_cons; [lia | apply disj_franges_nil].
Qed.

(** a store into the slots setdict's body writes after the first fill_window call (both: 0 .. 24, 40, 64, 120 .. 152): the state's cells stay *)
Lemma frame_disj : forall b n X len, sp <= b -> b + n <= sp + 184 ->
  (forall x, X <= x < X + len -> in_franges RGS x) -> disj_franges [(b, n)] X len.
Proof.
  intros b n X len H1 H2 HX x Hx [Hb|[]]. exact (HFRap x ltac:(lia) (HX x Hx)).
Qed.

Lemma SRI_frame : forall m s (b : Z) bs,
  SRI m s -> SC s ->
  (sp <= b /\ b + Z.of_nat (length bs) <= sp + 32) \/ (sp + 40 <= b /\ b + Z.of_nat (length bs) <= sp + 48) \/ (sp + 64 <= b /\ b + Z.of_nat (length bs) <= sp + 72) \/ (sp + 120 <= b /\ b + Z.of_nat (length bs) <= sp + 160) ->
  SRI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw b) bs) s.
Proof.
  intros m s b bs HRI HC Hb. open_fw. pose proof HC as (Cwl & Cpl & Chl & Cin & Cwr & Cws & Chs).
  assert (B : sp <= b /\ b + Z.of_nat (length bs) <= sp + 184) by lia.
  assert (Hag : agree_out [(b, Z.of_nat (length bs))] m (wbytes m (zw b) bs)).
  { apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia]. }
  assert (Hgr : forall x, m x <> None -> wbytes m (zw b) bs x <> None) by (intros x Hx; apply wbytes_grows; exact Hx).
  eapply (SRI_transport m _ s s [(b, Z.of_nat (length bs))] HRI Hag); try assumption.
  - intros x Hx. cbn in Hx. unfold LFF. cbn [in_franges]. lia.
  - apply (szst_keep_S m _ s _ HRI Hag). apply frame_disj; [lia | lia | intros x Hx; cbn; lia].
  - apply (szst_keep_W m _ s _ HRI HC Hag). apply frame_disj; [lia | lia | intros x Hx; cbn; lia].
  - apply (szst_keep_PV m _ s _ HRI HC Hag). apply frame_disj; [lia | lia | intros x Hx; cbn; lia].
  - apply (szst_keep_HD m _ s _ HRI HC Hag). apply frame_disj; [lia | lia | intros x Hx; cbn; lia].
  - apply (szst_keep_Z m _ s _ HRI Hag). apply frame_disj; [lia | lia | intros x Hx; cbn; lia].
  - apply (szst_keep_IN m _ s _ HRI HC Hag). apply frame_disj; [lia | lia | intros x Hx; cbn; lia].
Qed.

(** setdict's frame slots: 8-byte cells at sp + c, 0 <= c <= 176 (both: the body's slots end at 184, where the saved registers begin) *)
Fixpoint sslots (m : word -> option byte) (l : list (Z * Z)) : Prop :=
  match l with [] => True | (c, v) :: l' => cell s6a_segs m (sp + c) 8 v /\ sslots m l' end.

Definition sslots_in (l : list (Z * Z)) : bool := forallb (fun cv => (0 <=? fst cv) && (fst cv + 8 <=? 184)) l.

Lemma sslots_agree : forall l (F : franges) m m',
  sslots m l -> sslots_in l = true -> agree_out F m m' -> disj_franges F sp 184 -> sslots m' l.
Proof.
  induction l as [|[c v] l IH]; intros F m m' Hs Hin Hag Hd; [exact I|]. open_fw.
  destruct Hs as [Hc Hs]. cbn [sslots_in forallb fst] in Hin. apply andb_prop in Hin as [Hc1 Hin].
  apply andb_prop in Hc1 as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
  split; [|exact (IH F m m' Hs Hin Hag Hd)].
  eapply (cell_agree_out s6a_segs F m m'); [exact Hag | intros x Hx; apply Hd; cbn in Hx; lia | lia | cbn; lia | exact Hc].
Qed.

(** fill_window's write set misses the frame *)
Lemma LFW_frame : disj_franges LFW sp 184.
Proof.
  intros x Hx HL. open_fw. unfold FillWin6aA.LF, FW_STK in HL. cbn [in_franges] in HL.
  apply (HFRap x Hx). unfold RGS, dsl_SIZE, zsl_SIZE. cbn [in_franges]. lia.
Qed.

(** a store inside the state's regions misses the frame *)
Lemma sslots_rgs : forall l m (b : Z) bs,
  sslots m l -> sslots_in l = true -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
  (forall x, b <= x < b + Z.of_nat (length bs) -> in_franges RGS x) -> sslots (wbytes m (zw b) bs) l.
Proof.
  intros l m b bs Hs Hin H0 H1 HR. eapply (sslots_agree l [(b, Z.of_nat (length bs))] m); [exact Hs | exact Hin | |].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x Hx [Hb|[]]. exact (HFRap x Hx (HR x ltac:(lia))).
Qed.

End SD.

(** a frame slot through a store to another slot, and its own store; the offsets are numerals, checked by computation
    (FillWin6aA.cell_wo_sp / cell_ws_sp over setdict's frame above sp) *)
Lemma cell_wo_spp : forall (m : word -> option byte) (sp c d : Z) v bs,
  cell s6a_segs m (sp + c) 8 v -> 0 <= sp -> sp + 184 <= 2 ^ 64 -> length bs = 8%nat ->
  (0 <=? c) && (c + 8 <=? 184) && (0 <=? d) && (d + 8 <=? 184) && ((c + 8 <=? d) || (d + 8 <=? c)) = true ->
  cell s6a_segs (wbytes m (zw (sp + d)) bs) (sp + c) 8 v.
Proof.
  intros m sp c d v bs Hc Hsp0 Hsp Hl Hb. rewrite !Bool.andb_true_iff, Bool.orb_true_iff, !Z.leb_le in Hb.
  apply cell_write_other; [exact Hc | lia | cbn; lia | lia | rewrite Hl; cbn; lia | rewrite Hl; cbn; lia].
Qed.

Lemma cell_ws_spp : forall (m : word -> option byte) (sp c : Z) v,
  0 <= sp -> sp + 184 <= 2 ^ 64 -> (0 <=? c) && (c + 8 <=? 184) = true ->
  cell s6a_segs (wbytes m (zw (sp + c)) (Z_to_le_bytes 8 v)) (sp + c) 8 v.
Proof.
  intros m sp c v Hsp0 Hsp Hb. rewrite !Bool.andb_true_iff, !Z.leb_le in Hb. apply cell_write_same; cbn; lia.
Qed.

End FXG.

(* a slot of setdict's frame through a tower of frame stores, decided syntactically on the offsets *)
Ltac frame_towerP H0 H1 :=
  lazymatch goal with
  | |- cell _ (wbytes ?m (zw (?s + ?d)) ?bs) (?s + ?c) 8 ?v =>
      tryif constr_eq c d then (apply (cell_ws_spp m s c v); [exact H0 | exact H1 | reflexivity])
      else (apply (cell_wo_spp m s c d v bs); [frame_towerP H0 H1 | exact H0 | exact H1 | apply length_Z_to_le_bytes | reflexivity])
  | _ => assumption
  end.
