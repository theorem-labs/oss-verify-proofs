(*                          (            ,        row 33): r2 port of         D17b/D6A/FillWinF6aG.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FillWinF6aG. *)
(*                            's D6A/FillWinF6aG replayed in the footprint form (D6A/FillWinF6aK: FWF, symexF, mstepsF); the rest of this text is        's. *)
(*         (ASan deflate side,           ): fill_window on the dsl ASan image, composed: the read and the insert of one
   pass (the twin of FillWin6uD.tail_run), one pass of the loop (body_run's), the loop (loop_run's), and
   fill_window_correctA, the twin of FillWin6uD.fill_window_correct. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem TreeMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DKBase6a ShadowE1 ShadowSym RtCellsA Callee6a DeflKitA6a FillWin6aA FillWinF6aC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FillWinF6aP FillWinF6aB FillWinF6aS FillWinF6aR FillWinF6aD FillWinF6aE FillWinF6aF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt Ck6aProof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a CalleeFk6a FillWinF6aK.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmtF.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_FillWinF6aG () := KReplay.lz_vm "#$&&I47Corelib4Init5Logic2eq00I45stdpp9bitvector;definitions2bv00K!sc+7Numbers7BinNums1N02!sD=8positive!sKI3C89OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8PropExec4getrK!uBD1!tWG!sK>1Z!uB/!vj-4True01C!tP@4BvWfC9!u\T2E1:SymEx2Expr2zwC:!sjT4D17b3D6U:FillWin6uA3BSI!t]Z!sk&Mem5fp_wfC<!t`[UA3Tr23D6A6Segs6a8s6a_segs!szg!ud+aA6FW_STKI!vZU8ZlibSpec6zmodel<!ut'odel5fw_wf00C!s~fDeflateState9ds_w_size!t$s<ds_hash!t'%!xnc7fp_lookC56Stdlib6ZArith6BinInt1Z2lt!u8wlookahead!t's=MIN_LOOKAHEADC!yEr7wf!vMCe!#4-?1!{}g;!ta&F6aP8pro_runA!#8s9x00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!sl29Datatypes6option00!t683and00I!zLU4LibA5ExecF7mstepsF00!#9A_mkst!#4~m7s6a_rom!#4}q2RI!sxr4CSTL!#6srLREGSA!y'<4bool00!#44X9!#;[$Tac6reg_in!|%xclobK!u6A2!tGrG8fw!tF$A!#7Ec3zs!#6}f9!#5x%Lz;fill_window!tlY6MemRel9!s7$_out!|$sLFC!#3i7notK!#4LB2C>!x9q3FXG4Walk9loop_runA!tS<3nat!#E73!sE21I!#8l>0!zh=lis!sd$!#9n%9micromega:ZM!s1';!#:'$!um$!#7O3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!ye=!ur%!t[F4!sIE3!wG<8B!um&C!z8@CZ!sT$Checker_sound!#N$72eq!#N`-!#7671!t:A=!t:0C!zf<4find!#C/;3sub!sC=ad!s`=6of_na!#7=p@!#7=,_loop!#6Sq3FWX!#;+qC3fwk!szrF7hw_runA!v{}high!#Hp?3!uJs4epiA!s{s9restoredA!|u:x!|u4!#Hx,1C!#Hx_=!#Hx%_trans!#Atr?!#D<$_true_InA!~@+5Lists4List2In!#L^8or!#Kh95False00!#?B76eq_ind!sB88!sB%_r!s`<sym!uzsA!uz&app_falseAC!#?=;app!#HOb:!t=&sub!#K\rFWSA!#4{tL!#F:_6mapped!sjY8DSLayout8dsl_SIZE!sncp!#H^&!#:,;mul!t3b6p_prev!slehead!slestrm!slZZ!vU'z!wE'!#IizD!#9-2_wfA!wk=ltb!#]csds!tG&ater!t+s>ds!uT'!#c/i6ZIface7arr_len!#e'w!|9%!t$r7ds!|-%!s~v!#cli!vz&3ar!xwt8cs_input!uuw!~I$!s~vwrapI!|~t!s3%_state!#m+t;!v-%star!w2t>set!#33}:set!}3m!{3&8arr_fill!sym6wrap32!|1tWIN_INIT!#D477and!#Do;6or!sB$!#;5`5zp_in!vFm<!#7J%!wE%!#<1~!#<10bsA!#:fvblock_!|g%!#=8;pow".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

Lemma reg_in_true_InA : forall (r : reg) l, reg_in r l = true -> In r l.
Proof.
  intros r l. induction l as [|x l IH]; cbn [reg_in]; [discriminate|].
  intros H. apply Bool.orb_true_iff in H as [H|H].
  - left. symmetry. apply bv_eq. unfold bv_eqb in H. apply Z.eqb_eq in H. exact H.
  - right. apply IH. exact H.
Qed.

Lemma reg_in_app_falseA : forall (r : reg) l1 l2,
  reg_in r l1 = false -> reg_in r l2 = false -> reg_in r (l1 ++ l2) = false.
Proof.
  intros r l1 l2 H1 H2. induction l1 as [|x l IH]; cbn [reg_in app] in *; [exact H2|].
  apply Bool.orb_false_iff in H1 as [Hx Hl]. rewrite Hx, (IH Hl). reflexivity.
Qed.

(** read_buf of 0 bytes: nothing (avail_in > 0) *)
Lemma read_buf_zeroA : forall s off, 0 < cs_avail_in (ds_strm s) -> read_buf s (RB_window off) 0 = (s, 0).
Proof.
  intros s off Ha. unfold read_buf. cbv zeta. destruct (Z.ltb_spec 0 (cs_avail_in (ds_strm s))); [|lia].
  reflexivity.
Qed.

(** fill_window's callee clobbers: the temporaries and the arguments (the rest is kept or restored) *)
Definition fw_clobA : list reg := [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.
Variable ROM : (word -> option byte) -> Prop.
Variable RNG : footprint.
Hypothesis Hret : ret_ok ra.
Hypothesis HFW : fw_pre s6a_segs AddrA.d_static_l_desc AddrA.d_static_d_desc AddrA.d_static_bl_desc FW_STK mem S sp p zp ds.
Hypothesis HF : FWF RNG S sp p zp ds.
Hypothesis Hwrap : rb_wrap (ds_wrap ds).
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6a ROM.
Hypothesis HUB : FillWin6uA.ub_pre S p zp.
Hypothesis HSHW : SHW S p zp ds sp mem.
Hypothesis HAM : FWAM S p zp ds sp.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis AMEMSET : asan_memset_run6aFk.
Hypothesis ADLERF : adler32_run6aF.
Hypothesis CRCF : crc32_run6aF.
Hypothesis HINP : 0 < zp_in zp \/ arr_len (cs_input (ds_strm ds)) = 0.

Local Abbreviation W := (p_window p).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation LF := (FillWin6aA.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LF x -> IMG6A_LO <= x < IMG6A_HI -> False.
Local Abbreviation RI := (FillWin6aA.RI mem S sp p zp ds ra regs0 ROM).
Local Abbreviation CSTL := (FillWin6aA.CSTL ds).
Local Abbreviation LREGSA := (FillWin6aA.LREGSA S sp).
Local Abbreviation LREGSB := (FillWinF6aD.LREGSB S sp).
Local Abbreviation FWX := (FillWin6aA.FWX S sp).
Local Abbreviation BSI := FillWin6uA.BSI.
Local Abbreviation moreof := (FillWinF6aB.moreof ds).
Local Abbreviation ILINV := (FillWinF6aE.ILINV ds).

Local Abbreviation pro_runA :=
  (FillWinF6aP.pro_runA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 HROM ROM_local HUB HSHW HAM HLFimg).
Local Abbreviation h_noslideA :=
  (FillWinF6aB.h_noslideA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 ROM_local HSHW HAM HLFimg).
Local Abbreviation slide_runA :=
  (FillWinF6aS.slide_runA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 ROM_local HUB HSHW HAM AMEMCPY HLFimg).
Local Abbreviation rb_exitA := (FillWinF6aC.rb_exitA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 HUB HSHW HAM HINP HLFimg).
Local Abbreviation rb_zeroA := (FillWinF6aC.rb_zeroA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 HUB HSHW HAM HINP HLFimg).
Local Abbreviation rb_runA :=
  (FillWinF6aR.rb_runA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 ROM_local HUB HSHW HAM AMEMCPY ADLERF CRCF HINP
     HLFimg).
Local Abbreviation lk_smallA :=
  (FillWinF6aD.lk_smallA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 ROM_local HUB HSHW HAM HINP HLFimg).
Local Abbreviation lk_bigA :=
  (FillWinF6aD.lk_bigA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 ROM_local HUB HSHW HAM HINP HLFimg).
Local Abbreviation il_loopA := (FillWinF6aE.il_loopA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 ROM_local HUB HSHW HAM HLFimg).
Local Abbreviation condA := (FillWinF6aE.condA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 HUB HSHW HAM HLFimg).
Local Abbreviation hw_runA :=
  (FillWinF6aF.hw_runA mem S sp p zp ds ra regs0 ROM RNG HFW HF HD2 PV2 ROM_local HUB HSHW HAM AMEMSET HLFimg).
Local Abbreviation epiA := (FillWinF6aF.epiA mem S sp p zp ds ra regs0 ROM RNG Hret HFW HF HD2 PV2 HAM).

Local Ltac open_fw := open_fwpre HFW; unfold FW_STK in *.

(** * The model's facts (FillWin6uD's, for the twin's own section) *)

Lemma read_buf_bsA : forall s off more,
  ds_block_start (fst (read_buf s (RB_window off) more)) = ds_block_start s
  /\ ds_strstart (fst (read_buf s (RB_window off) more)) = ds_strstart s.
Proof.
  intros s off more. unfold read_buf. destruct (_ =? 0); [split; reflexivity|].
  cbn [fst]. dsred. split; reflexivity.
Qed.

Lemma fill_window_insert_bsA : forall n s str,
  ds_block_start (fill_window_insert n s str) = ds_block_start s
  /\ ds_strstart (fill_window_insert n s str) = ds_strstart s.
Proof.
  induction n as [|n IH]; intros s str; cbn [fill_window_insert]; [split; reflexivity|].
  destruct (negb _); [|split; reflexivity]. cbv zeta.
  destruct (_ <? _); [dsred; split; reflexivity|].
  lazymatch goal with |- context [fill_window_insert n ?s2 (str + 1)] =>
    destruct (IH s2 (str + 1)) as [E1 E2]; rewrite E1, E2 end.
  dsred. split; reflexivity.
Qed.

Lemma fw_insert_bsA : forall s,
  ds_block_start (fw_insert s) = ds_block_start s /\ ds_strstart (fw_insert s) = ds_strstart s.
Proof.
  intros s. unfold fw_insert. destruct (_ <=? _); [|split; reflexivity]. cbv zeta.
  match goal with |- context [fill_window_insert ?n ?s2 ?str] =>
    destruct (fill_window_insert_bsA n s2 str) as [E1 E2]; rewrite E1, E2 end.
  dsred. split; reflexivity.
Qed.

Lemma fill_window_body_BSIA : forall s,
  fw_wf ws hs s -> ds_lookahead s < MIN_LOOKAHEAD -> BSI s ->
  let '(s', _) := fill_window_body s ws in BSI s'.
Proof.
  intros s HW Hlook HB. open_fw. open_wf HW. rewrite fill_window_body_eq.
  unfold FillWin6uA.BSI in *. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
  destruct (Z.leb_spec (ws + (ds_w_size s - (258 + 3 + 1))) (ds_strstart s)) as [Sl|Ns].
  - set (s7 := fw_slide s ws (fw_more s)).
    assert (HB7 : ds_strstart s7 - 2 ^ 62 <= ds_block_start s7 < 2 ^ 62).
    { (* zlib 1.4 (mmap-port           ): slide_hash ends with set_slid, which dsred does not list *)
      subst s7. unfold fw_slide. cbv zeta. unfold slide_hash, set_slid. dsred. destruct (_ <? _); dsred; lia. }
    destruct (cs_avail_in (ds_strm s7) =? 0); [exact HB7|].
    destruct (read_buf_bsA s7 (ds_strstart s7 + ds_lookahead s7) (wrap32 (fw_more s + ws))) as [E1 E2].
    destruct (read_buf s7 (RB_window (ds_strstart s7 + ds_lookahead s7)) (wrap32 (fw_more s + ws))) as [s2 n].
    cbn [fst] in E1, E2.
    match goal with |- context [fw_insert ?sx] => destruct (fw_insert_bsA sx) as [F1 F2]; rewrite F1, F2 end.
    dsred. rewrite E1, E2. exact HB7.
  - destruct (cs_avail_in (ds_strm s) =? 0); [exact HB|].
    destruct (read_buf_bsA s (ds_strstart s + ds_lookahead s) (fw_more s)) as [E1 E2].
    destruct (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) (fw_more s)) as [s2 n].
    cbn [fst] in E1, E2.
    match goal with |- context [fw_insert ?sx] => destruct (fw_insert_bsA sx) as [F1 F2]; rewrite F1, F2 end.
    dsred. rewrite E1, E2. exact HB.
Qed.

Lemma fill_window_high_wfA : forall s, fw_wf ws hs s -> fw_wf ws hs (fill_window_high s).
Proof.
  intros s HW. pose proof (wf_wsr _ _ _ HW) as Lws. pose proof (wf_sl _ _ _ HW) as Vsl. pose proof (wf_look _ _ _ HW) as Vlook.
  pose proof (wf_wsz _ _ _ HW) as Vwsz. pose proof (wf_ins _ _ _ HW) as Vins. pose proof (wf_hw _ _ _ HW) as Vhw.
  unfold fill_window_high, WIN_INIT, MAX_MATCH. rewrite Vwsz. pose proof HW as HW'.
  destruct (Z.ltb_spec (ds_high_water s) (2 * ws)); [|exact HW]. cbv zeta.
  destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s)).
  - destruct HW; constructor; dsred; try assumption.
    + rewrite arr_len_fill. assumption.
    + destruct (Z.ltb_spec 258 (2 * ws - (ds_strstart s + ds_lookahead s))); lia.
    + intros i Hi. rewrite arr_get_fill.
      destruct (_ && _); [lia | match goal with Hb : forall j, _ -> 0 <= arr_get (ds_window s) j < 256 |- _ => apply Hb; exact Hi end].
  - destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s + ds_lookahead s + 258)); [|exact HW].
    destruct HW; constructor; dsred; try assumption.
    + rewrite arr_len_fill. assumption.
    + destruct (Z.ltb_spec (2 * ws - ds_high_water s) (ds_strstart s + ds_lookahead s + 258 - ds_high_water s)); lia.
    + intros i Hi. rewrite arr_get_fill.
      destruct (_ && _); [lia | match goal with Hb : forall j, _ -> 0 <= arr_get (ds_window s) j < 256 |- _ => apply Hb; exact Hi end].
Qed.

Lemma fill_window_high_bsA : forall s,
  ds_block_start (fill_window_high s) = ds_block_start s /\ ds_strstart (fill_window_high s) = ds_strstart s.
Proof.
  intros s. unfold fill_window_high. destruct (_ <? _); [|split; reflexivity]. cbv zeta.
  destruct (_ <? _); [dsred; split; reflexivity|]. destruct (_ <? _); [dsred; split; reflexivity|]. split; reflexivity.
Qed.

(** * One pass *)

(** the read (avail_in <> 0) and the insert: from f + 0x370 to the loop test (U's tail_run) *)
Lemma tail_runA : forall regs m s more,
  RI m s -> fw_wf ws hs s -> CSTL s -> FWX m -> LREGSA regs -> getr regs 8 = zw more ->
  0 <= more -> more = 2 * ws - ds_strstart s - ds_lookahead s -> cs_avail_in (ds_strm s) <> 0 ->
  let r := read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more in
  let s' := fw_insert (set_lookahead (fst r) (ds_lookahead (fst r) + snd r)) in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x394)) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_fill_window + 0x77c)) : word) m' s6a_rom)
    /\ RI m' s' /\ CSTL s' /\ FWX m' /\ LREGSB R /\ getr R 12 = zw (ds_lookahead s')
    /\ (forall x : reg, reg_in x fwk = false -> getr R x = getr regs x).
Proof.
  intros regs m s more HRI HW HK HX HL H8 Hm0 Hmore Hai r s'. open_fw. open_wf HW.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  assert (Hrw : rb_wrap (ds_wrap s)) by (rewrite Kwr; exact Hwrap).
  assert (HRB : exists R1 m1, mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x394)) : word) m s6a_rom)
                                (mkst R1 ((waddr! (AddrA.f_fill_window + 0x538)) : word) m1 s6a_rom)
                  /\ RI m1 (fst r) /\ CSTL (fst r) /\ FWX m1 /\ FillWinF6aC.LREGSN S sp R1 (snd r)
                  /\ (forall x : reg, reg_in x fwk = false -> getr R1 x = getr regs x)).
  { destruct (Z.eq_dec more 0) as [M0|M0].
    - destruct (rb_zeroA regs m s more HRI HW HK HL H8 M0 Hai) as (R1 & Hms1 & HL1 & Hfr1).
      subst r. rewrite M0. rewrite read_buf_zeroA by lia. cbn [fst snd].
      exists R1, m. split; [exact Hms1|]. split; [exact HRI|]. split; [exact HK|]. split; [exact HX|].
      split; [exact HL1 | fr_weak Hfr1].
    - destruct (rb_runA regs m s more HRI HW HK HX HL H8 ltac:(lia) Hai Hrw)
        as (R1 & m1 & Hms1 & HRI1 & HK1 & HX1 & HL1 & Hfr1).
      exists R1, m1. split; [exact Hms1|]. split; [exact HRI1|]. split; [exact HK1|]. split; [exact HX1|].
      split; [exact HL1 | exact Hfr1]. }
  destruct HRB as (R1 & m1 & Hms1 & HRI1 & HK1 & HX1 & HL1 & Hfr1).
  destruct (read_buf_wf ws hs s (ds_strstart s + ds_lookahead s) more HW eq_refl Hm0 ltac:(lia))
    as (HW2 & HC2 & EL2 & ES2 & EI2 & ESH2 & EHM2 & EWM2 & EIH2 & Hn & Hpos & EA2).
  subst r. set (r := read_buf s (RB_window (ds_strstart s + ds_lookahead s)) more) in *.
  destruct r as [s2 n]. cbn [fst snd] in *.
  subst s'. unfold fw_insert, MIN_MATCH. dsred. rewrite EL2, ES2, EI2 in *.
  destruct (Z.leb_spec 3 (ds_lookahead s + n + ds_insert s)) as [Big|Small].
  - destruct (lk_bigA R1 m1 s2 n HRI1 HW2 HK1 HX1 HL1 ltac:(lia) ltac:(rewrite ES2, EL2; lia)
                ltac:(rewrite EL2, EI2; lia))
      as (R2 & m2 & Hms2 & HRI2 & HK2 & HX2 & HL2 & HIL2 & Hfr2).
    rewrite EL2, ES2, EI2 in *.
    cbv zeta.
    set (str := ds_strstart s - ds_insert s) in *.
    set (s3 := set_ins_h (set_ins_h (set_lookahead s2 (ds_lookahead s + n)) (arr_get (ds_window s2) str))
           (update_hash (set_ins_h (set_lookahead s2 (ds_lookahead s + n)) (arr_get (ds_window s2) str))
              (arr_get (ds_window s2) str)
              (arr_get (ds_window s2) (str + 1)))) in *.
    assert (HIV : ILINV s3 str).
    { unfold FillWinF6aE.ILINV. subst s3. dsred. rewrite ?ES2, ?EI2, ?ESH2, ?EHM2, ?EWM2.
      pose proof (update_hash_range (set_ins_h (set_lookahead s2 (ds_lookahead s + n)) (arr_get (ds_window s2) str))
                    (arr_get (ds_window s2) str) (arr_get (ds_window s2) (str + 1)) ltac:(dsred; lia)) as Hh.
      revert Hh. dsred. intros Hh.
      repeat match goal with |- _ /\ _ => split end; try lia.
      - intros i Hi. apply (wf_wb _ _ _ HW2). exact Hi.
      - intros i Hi. apply (wf_pb _ _ _ HW2). exact Hi.
      - intros i Hi. apply (wf_hb _ _ _ HW2). exact Hi. }
    destruct (il_loopA (Z.to_nat (ds_insert s)) R2 m2 s3 str ltac:(subst s3; dsred; lia) HRI2 HK2 HX2 HL2 HIL2 HIV
                ltac:(subst s3; dsred; lia))
      as (R3 & m3 & Hms3 & HRI3 & HK3 & HX3 & HL3 & B12 & Hfr3).
    replace (Z.to_nat (ds_insert s3)) with (Z.to_nat (ds_insert s)) in * by (subst s3; dsred; rewrite EI2; reflexivity).
    destruct (fill_window_insert_wf (Z.to_nat (ds_insert s)) ws hs s3 str ltac:(subst s3; dsred; lia)
                ltac:(subst s3; destruct HW2; constructor; dsred; try assumption; try lia;
                      pose proof (update_hash_range (set_ins_h (set_lookahead s2 (ds_lookahead s + n)) (arr_get (ds_window s2) str))
                        (arr_get (ds_window s2) str) (arr_get (ds_window s2) (str + 1)) ltac:(dsred; lia)) as Hh;
                      revert Hh; dsred; intros Hh; lia)
                ltac:(lia) ltac:(subst s3; dsred; lia) ltac:(subst s3; dsred; lia))
      as (_ & _ & EL3 & _ & _).
    replace (Z.to_nat (ds_insert s3)) with (Z.to_nat (ds_insert s)) in EL3 by (subst s3; dsred; rewrite EI2; reflexivity).
    exists R3, m3.
    split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]]|].
    split; [exact HRI3|]. split; [exact HK3|]. split; [exact HX3|]. split; [exact HL3|].
    split; [rewrite B12, EL3; subst s3; dsred; reflexivity | fw_chain].
  - destruct (lk_smallA R1 m1 s2 n HRI1 HW2 HK1 HX1 HL1 ltac:(lia) ltac:(rewrite ES2, EL2; lia)
                ltac:(rewrite EL2, EI2; lia))
      as (R2 & m2 & Hms2 & HRI2 & HK2 & HX2 & HL2 & B12 & Hfr2).
    rewrite EL2 in *.
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HRI2|]. split; [exact HK2|]. split; [exact HX2|]. split; [exact HL2|].
    split; [rewrite B12; dsred; reflexivity | fw_chain].
Qed.

(** one pass of the loop, from its head (f + 0x144) to the loop test, or out with avail_in = 0 (U's body_run) *)
Lemma body_runA : forall regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGSA regs -> BSI s -> ds_lookahead s < MIN_LOOKAHEAD ->
  let '(s', brk) := fill_window_body s ws in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x14c)) : word) m s6a_rom)
                 (mkst R (if brk then ((waddr! (AddrA.f_fill_window + 0x920)) : word)
                          else ((waddr! (AddrA.f_fill_window + 0x77c)) : word)) m' s6a_rom)
    /\ RI m' s' /\ CSTL s' /\ FWX m'
    /\ (if brk then LREGSA R else LREGSB R /\ getr R 12 = zw (ds_lookahead s'))
    /\ (forall x : reg, reg_in x fwk = false -> getr R x = getr regs x).
Proof.
  intros regs m s HRI HW HK HL HBS Hlook. open_fw. open_wf HW.
  pose proof HK as (Kwl & Kpl & Khl & Kin & Kwr & Kws & Khs).
  rewrite fill_window_body_eq.
  unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *.
  assert (Hmore : fw_more s = moreof s).
  { unfold fw_more, FillWinF6aB.moreof. rewrite Vwsz. rewrite wrap32_id by lia. lia. }
  rewrite Hmore. rewrite Vws.
  destruct (Z.leb_spec (ws + (ws - (258 + 3 + 1))) (ds_strstart s)) as [Sl|Ns].
  - destruct (slide_runA regs m s HRI HW HK HL ltac:(lia))
      as (R1 & m1 & Hms1 & HRI1 & HK1 & HX1 & HL1 & A8 & A22 & Hfr1).
    cbv zeta in HRI1, HK1.
    set (s7 := slide_hash (FillWin6aA.slide_fields ds (set_window s (arr_blit (ds_window s) 0 (ds_window s) ws
                 (ds_strstart s + ds_lookahead s - ws))))) in *.
    destruct (fw_slide_wf ws hs s (moreof s) HW ltac:(lia) ltac:(unfold FillWinF6aB.moreof; lia)) as (HW7 & HC7 & HL7 & HS7).
    assert (E7 : fw_slide s ws (moreof s) = s7).
    { subst s7. unfold fw_slide, FillWin6aA.slide_fields. cbv zeta.
      replace (wrap32 (ws - moreof s)) with (ds_strstart s + ds_lookahead s - ws)
        by (unfold FillWinF6aB.moreof; rewrite wrap32_id by lia; lia).
      reflexivity. }
    rewrite E7 in HW7, HC7, HL7, HS7 |- *.
    replace (wrap32 (moreof s + ws)) with (ws + moreof s) by (unfold FillWinF6aB.moreof; rewrite wrap32_id by lia; lia).
    destruct (Z.eqb_spec (cs_avail_in (ds_strm s7)) 0) as [A0|A0].
    + destruct (rb_exitA R1 m1 s7 (ws + moreof s) HRI1 HW7 HK1 HL1 A8 ltac:(unfold FillWinF6aB.moreof; lia) A0)
        as (R2 & Hms2 & HL2 & Hfr2).
      exists R2, m1. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI1|]. split; [exact HK1|]. split; [exact HX1|]. split; [exact HL2 | fw_chain].
    + destruct (tail_runA R1 m1 s7 (ws + moreof s) HRI1 HW7 HK1 HX1 HL1 A8
                  ltac:(unfold FillWinF6aB.moreof; lia) ltac:(rewrite HS7, HL7; unfold FillWinF6aB.moreof; lia) A0)
        as (R3 & m3 & Hms3 & HRI3 & HK3 & HX3 & HL3 & C12 & Hfr3).
      destruct (read_buf s7 (RB_window (ds_strstart s7 + ds_lookahead s7)) (ws + moreof s)) as [s2 n].
      exists R3, m3. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms3]|].
      split; [exact HRI3|]. split; [exact HK3|]. split; [exact HX3|]. split; [split; [exact HL3 | exact C12] | fw_chain].
  - destruct (h_noslideA regs m s HRI HW HK HL ltac:(lia)) as (R1 & m1 & Hms1 & HRI1 & HX1 & HL1 & A8 & A22 & Hfr1).
    destruct (Z.eqb_spec (cs_avail_in (ds_strm s)) 0) as [A0|A0].
    + destruct (rb_exitA R1 m1 s (moreof s) HRI1 HW HK HL1 A8 ltac:(unfold FillWinF6aB.moreof; lia) A0)
        as (R2 & Hms2 & HL2 & Hfr2).
      exists R2, m1. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI1|]. split; [exact HK|]. split; [exact HX1|]. split; [exact HL2 | fw_chain].
    + destruct (tail_runA R1 m1 s (moreof s) HRI1 HW HK HX1 HL1 A8
                  ltac:(unfold FillWinF6aB.moreof; lia) ltac:(unfold FillWinF6aB.moreof; lia) A0)
        as (R3 & m3 & Hms3 & HRI3 & HK3 & HX3 & HL3 & C12 & Hfr3).
      destruct (read_buf s (RB_window (ds_strstart s + ds_lookahead s)) (moreof s)) as [s2 n].
      exists R3, m3. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms3]|].
      split; [exact HRI3|]. split; [exact HK3|]. split; [exact HX3|]. split; [split; [exact HL3 | exact C12] | fw_chain].
Qed.

(** * The loop *)

Lemma loop_runA : forall f regs m s,
  RI m s -> fw_wf ws hs s -> CSTL s -> LREGSA regs -> BSI s ->
  ds_lookahead s < MIN_LOOKAHEAD -> MIN_LOOKAHEAD - ds_lookahead s <= Z.of_nat f ->
  let s' := fill_window_loop f s ws in
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_fill_window + 0x14c)) : word) m s6a_rom)
                 (mkst R ((waddr! (AddrA.f_fill_window + 0x920)) : word) m' s6a_rom)
    /\ RI m' s' /\ CSTL s' /\ fw_wf ws hs s' /\ BSI s' /\ FWX m' /\ LREGSA R
    /\ (forall x : reg, reg_in x fwk = false -> getr R x = getr regs x).
Proof.
  induction f as [|f IH]; intros regs m s HRI HW HK HL HBS Hlook Hfuel s'; subst s'.
  { exfalso. unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in *. change (Z.of_nat 0) with 0 in Hfuel. lia. }
  rewrite fill_window_loop_step.
  pose proof (body_runA regs m s HRI HW HK HL HBS Hlook) as HB.
  pose proof (fill_window_body_wf ws hs s HW Hlook) as HWB.
  pose proof (fill_window_body_BSIA s HW Hlook HBS) as HBB.
  destruct (fill_window_body s ws) as [s1 brk].
  destruct HB as (R1 & m1 & Hms1 & HRI1 & HK1 & HX1 & HL1 & Hfr1).
  destruct HWB as (HW1 & HC1 & Hprog).
  destruct brk.
  - exists R1, m1. split; [exact Hms1|]. split; [exact HRI1|]. split; [exact HK1|]. split; [exact HW1|].
    split; [exact HBB|]. split; [exact HX1|]. split; [exact HL1 | exact Hfr1].
  - destruct HL1 as (HL1 & A12). specialize (Hprog eq_refl).
    pose proof (wf_ai _ _ _ HW1) as Vai1. pose proof (wf_wsr _ _ _ HW1) as Lws.
    pose proof (wf_look _ _ _ HW1) as Vlook1. pose proof (wf_sl _ _ _ HW1) as Vsl1.
    pose proof (wf_ins _ _ _ HW1) as Vins1.
    destruct (condA R1 m1 s1 HRI1 HK1 HL1 A12 Vai1 ltac:(lia)) as (R2 & Hms2 & HL2 & Hfr2).
    destruct ((ds_lookahead s1 <? MIN_LOOKAHEAD) && negb (cs_avail_in (ds_strm s1) =? 0)) eqn:Ec.
    + apply andb_prop in Ec as [El _]. apply Z.ltb_lt in El.
      destruct (IH R2 m1 s1 HRI1 HW1 HK1 HL2 HBB El ltac:(rewrite Nat2Z.inj_succ in Hfuel; lia))
        as (R3 & m3 & Hms3 & HRI3 & HK3 & HW3 & HB3 & HX3 & HL3 & Hfr3).
      exists R3, m3.
      split; [eapply mstepsF_trans; [exact Hms1 | eapply mstepsF_trans; [exact Hms2 | exact Hms3]]|].
      split; [exact HRI3|]. split; [exact HK3|]. split; [exact HW3|]. split; [exact HB3|]. split; [exact HX3|].
      split; [exact HL3 | fw_chain].
    + exists R2, m1. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
      split; [exact HRI1|]. split; [exact HK1|]. split; [exact HW1|]. split; [exact HBB|]. split; [exact HX1|].
      split; [exact HL2 | fw_chain].
Qed.

(** * fill_window *)

Theorem fill_window_correctA :
  getr regs0 1 = ra -> getr regs0 2 = zw sp -> getr regs0 10 = zw S -> BSI ds ->
  exists R m', mstepsF s6a_segs RNG (mkst regs0 ((waddr! AddrA.f_fill_window) : word) mem s6a_rom) (mkst R ra m' s6a_rom)
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r fw_clobA = false -> getr R r = getr regs0 r)
    /\ zstR m' S p zp (fill_window ds)
    /\ fw_wf ws hs (fill_window ds) /\ CSTL (fill_window ds) /\ BSI (fill_window ds)
    /\ agree_out LF mem m' /\ (forall x, mem x <> None -> m' x <> None) /\ ROM m'.
Proof.
  ltac2:(KReplay.run1z (kr_t_FillWinF6aG ()) [] "#+'wp%1p%2p%3p%4p%5p'2p'3g0000S10g000JS11g000mS12g001KS13Q!s%1g0020S14O1O1S15O1S16!s2%7O1S18O1S19O1S1:g002US1;p,5regs0g003VS1<Q!t&$49S1=!sy$!sq&>O1S1?g004^S1@!s=$g005<S1Ag005XS1BQ1?Q!sA&O2dO3S1CO2p,2raO3Q10Q1:Q!t=,Q1<!sV'!t3,DQ1AQ!so&D!sj&EO2g006;S1Fp,2spO1!stD!tz$GO1S1H!sw-H!sw$O2Q1Fp,1SO1O3g007?S1Ip,2ds!uG$8Jg009QS1J!ss'!s%/=!s+1!s//!s5+!s8%!uG&KO1S1LO1S1MO1!s$,S1N!s,%O!s</!s9%P!tG:=Q!sT7Q!tu=!s/%N!sZ3!s^%Rg00:eS1Sp,3memp,1S!v|$p,1pp,2zp!v1$p,3HFWO<g00<;S1Tg00=SS1U!vN,>mS1V!s5&!s,%3g00@JQ1JQ1PQ1QQ1RQ!t4MASS1Wg00AoS1X!t4,CLS1Y!xv$DjQ!tM+Q!tH1f1O4g00FBS1Zg00F^S1[Q!sl+!sd$G<p,2fx!t\B2ra!yn'p,3ROMp,3RNG!tu%p,2HFp,3HD2p,3PV2p,4H!sJ$9ROM_localp,3HUBp,4HSHWp,3HAMp,6HLFimgf6f5f4OHg00HUS1\g00Ho!z^$:O2S1]Q1]Q1\Q!}V$I[Q11Q12Q!}z'^O1S1_pB1!~r$`Q1`g00J=S1ag00JXS1bQ1J!t|%g00K`S1c!ug&!|5-9!yI-=!{473!{44!s+%5O1S1dO1S1e!t]%f!yd'g!y{7O1S1h!}6'9Q1h!}6$Q1:e!wF%g00LaS1iO5Q!tu&f1!to4!|n/!tZ/!t@<j!t@-j!t@+S1kf0Q1iO5O4Q!vL$N4S1l!xwSf0!yd%;S1m!sm%OFS1n!sU'dsO2S1o!s@%PZS1p!t%+f1O3S1q!x>$?O1S1rQ10g00R0S1sg00RPS1tf0g00SWS1u!zl$U0S1vO3S1w!#5F'f3f1O2S1x!#5R,!s8%yO3S1z!y1%i201rpB1120O2O2O2S1{O2i212m1pB0121O2i221R!s3$2O2!z0$!z9+`!s%$aQ!yd-Q!y_:hQ1AO3!ve%!v}$S1|!x<5j!sL$S1}!wJ-{O2!tY'S1~!tW%!tUF!t+-!wf$!xD/!vD,1!#8^&D!tH%20O2S21Q!#99,S22!sY$r!s\$sQ!wD&UPS23O2Q!w?$24Q!vq'!vl%!xH%ViS25!#57-f0!xV%!yT&g00WnS26!#4$&9!t7$T!#4g6Q!sL,3S27!sO$!ye%!s@-2S28!s@$I!s;-1S29!t]%YGS2:g00ZN!{/3dsO4S2;!we%f0O3!sl$:g00[`S2<!up$_!sD+1g00\9S2=Q1^O1S2>O3O1S2?Q!sP'f2f1O1Q!s?%!z$'31x!v:$3!|0'O1!z2%!z8&2@!s/%i242m'!xV$4!xi&2S2AO2S2Bf0!xb$~!xeG2Q!y]0aQ!}@$Q!}+$Q!}#/2O3S2C!xO$!|N-4!|<$2DQ1yO3!xI/!u#'!zS%Q!tc%!tW?4!tWK4O3S2E!tW36!tW%F!tW<!tI>5Q1}f1!tI/!#4xT!#=D%;!u&95O3S2G!u&37!u&%H!u&:!vS&!u&97Q1}f3!u&a4!u&@8O3S2I!u&3:!u&%J!u&;!tXY5!tX@9O3S2K!tX3;!tX%L!tX8!vZ&!tXU7!tX@<O3S2M!tX3>!tX%N!tX9!so8=O3S2O!so3?!so%P!so6!uG&!so4@O3S2Q!so3B!so%R!so7!sg2AO3S2S!sg3C!sg%T!sg4!tV&!sg-CO3!sd3F!sd%U!sd4g00\[g00^>S2VQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%\g00^]!#HX8!s$~!s$~!s$~!s$~!s$~!s$TS2WfEfAp,2dsf9fKf5f1fLfJg00_<S2Xg00_Zg00`:S2YO1g00`fQ!s0&aFQ2Xf!#TY$adQ2X!s<$bBg00bfS2Z!s8'cQS2[g00d0S2\Q2\g00dPS2]g00e0S2^Q!sQ&Q2[Q!sG$Q!sB%TS2_Q!tQ$f?S2`Q2XQ1[!t<$fbS2ag00gI!s;$4O2S2bO4g00glS2cO7Q2=Q2\O1Q!t+9Q!t#'hL!s-&oS2dQ2XQ!s+&!t;%@!#Qu&8!vK'eO2!sC-!#\#'2fO2O3!s@-4O1!s8%bO3Q2a!sZ1!s%%7!wI,gO2O4Q2cO7O8g00iR!u&,]!uf$j4f0f!s/$fS2hQ1sg00k@S2iO2S2j!#M%$g00k`f0f2O2Q2iO3dg00lL!vS%f1O3O4i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!#Q9$8!so$ZQ1[f0O2Q1Zg00lkS2kg00mHS2lQ2lQ2eQ2fO2!ux,f1O2Q2gO2!#=;,8f0!#[,+fJO2i297__arith!tG$9Q1ZQ2kQ1Y!#[U1meQ2WO1O2eO;!#RaKfGQ1kfCQ!#W_A!#Y8-!#YM4=Q!#Y3&O1S2mO!|W8n!#Wq+2n!#Wq+2o!#K=0!#WlUg00nEQ2W!#Px$!#QN'O3S2pO;S2q!t#$!#Q?&pO2S2r!s9$!#Q{9pO3S2s!sH$IQ2pO1S2t!#QS$ocS2u!#BZ+0O3S2v!sO$q!#T&2116S2w!#T&'x!#B}&xQ1;fIf!{f$!xe-3O!#Pu,!#Nv%!#Ph'!#WyMfHQ1}fD!x>9!wJ$O3S2y!w:&S2z!w=%!vB%!v5%!uq%!ui$Q!uT/!u:2J!#E<${!u=MQ!#Rz'!u:BJQ1}fF!u:%!tp^L!tp%|!tpG!tbDKQ1}fG!vv12Q!vh+!tsG!#Tn$!ts+2DQ1;fM!xyI!#Tq;!tY&MQ1}fI!tm14!tmRE!tm1FQ1;fO!vb%}!tp?!tb;NQ1}fJ!tb15Q2y!#UCcQ2p!#P1$!uA6!}U-1!#[i$!#UP$!uN,HQ1;fP!uN%~!uN=!#UV5!u:&PQ1}fL!uN17Q2y!#Ugc!uNJ4!uN&I!uN1JQ1;fS!uN$30!uN>!tkY5!tkJ5!tk&K!tk1LQ1;fT!tk%1!tk;!#V5\!tkJ8!tk&M!tk1NQ1;fW!tk%!}B<!t+E9!t+&O!t+1PQ1;fX!t+%3!t+9!uo%!t+A<!t+&Q!t+1RQ1;f[!t+%4!t+:!s|>=!s|&S!s|1TQ1;f\!s|%5!s|7!u$&!s|:@!#es%!#WN,D!#WN$!t1,UQ1;f_!t1%6!t18!t%8A!t%5E!t%21;fG!s~%7Q1;f`!s2%8!t25!u;&!t24D!t25H!u53{Q1;fc!t%%9!t%6!sy2E!sy5I!u,5K!sv%!s2$d!s2%;!t&3!u'&!t&-G!t&5L!t&5N!sv%<Q1;fg!s2%=!t&4!sm2M!ul3}Q1;fh!sd%>!sd1!#]14O!tS5R!sa%?Q1;fk!s2%@!sm1g012Jp,!#zvt!#zoA7AMEMSET!#zy+QfMQ2pfEf=fAf5f1OM!#BdLSQ2ofO!#G|E!$%M3!#Ge93A!#Ge+3A!#Ge+3B!#Gee13b!#Ff$3CO;S3D!sp$!wy'1Q1EO2Q1FQ2l!sy$g015!$'+4GO1S3E!u&-2O1S3F!xq3xQ1;fUf!#A&2!#i6%!#Fu\TQ2yfP!w79!vZ$O3S3G!#Fu&3H!vM%!ua/21Q3FO3S3I!u$6V!zj%J!u'E!#FcKVQ2yfR!u$%!t^1!tP5!#9-1!tG2!t9DWQ2yfS!#F:2!v,+!v&51;f2Q20O2Q!x04!#F4$Y!x0A!#F+BYQ2yfU!#F+2!t_A4!t_$S3K!tb6FQ!#;B1!#ov-!tN6ZQ2yfV!#Ep23G!#Epd3C!#n{%!u,'5!u,&L!u,6HQ!#<K1!#pK-!u,6\Q2yfX!#EO23G!#EOd!u,48!xm;JQ!#=D1!#pu+!#E'V!tG49!tG;LQ!#=Y10!#D__!tG4<!tG;NQ!#=w1!#q}&!s`'=!s`;PQ!#=U1!#qv&!s`'?!s`;RQ!#=310g015^!#;^_4Hret!#;e;3HAMfAf=Q3Cf5f1OF!#6z,!|S9BQ3Bf>!zL10!tN$!s<&!zN&!uc'0!#9?&!u,$!$@G$!sE1!$AW-!s@1!$@^'6O1S3M!$@V+3M!$AO$3NO2!$A8-3NO2!sm>dO1S3O!sm-O!sm&P!sm2P!sm@eO1S3Q!sm-Q!sm&R!sm2R!sm@=!t_$O1S3S!sr-S!sr&T!sr2T!sr?3EO1S3U!sm-U!sm&V!sm2V!taCG!ta%W!sr-W!sr&X!sr2X!sr@!#@i$>O1S3Y!sz%Z!sz-Z!sz&[!sz2[!tnB!sr'\!sr-\!sr&]!sr2]!tnCL!sr%^!sr-^!sr&_!sr2_!sr@MO1S3`!sm-`!sm&a!sm2a!vQFKO1S3b!ti%c!sz-c!sz&d!sz2d!vQC!sr&e!sr-e!sr&f!sr2!#ky$!#c[273S3gO!#c[%3h!t7,2!#AW$iQ1;fD!#>[:!s$;!#Cu5!#3y8CQ3Gf?!#3y7?!#3y8!#7S$!$;/,3j!v?<4O1!#DW%k!#47'S3l!sV83M!sQ&m!vV2mO2S3nO3S3o!s_9O!s_&p!s_2pO2S3qO3S3r!s_9Q!s_&s!s_2sO2S3tO3S3u!s_9S!s_&v!s_2vO2S3wO3S3x!s_9U!s_&y!s_2yO2S3zO3S3{!s_9W!s_&|!s_2|O2S3}O3S3~!s_9Z!s_%40!s_140O2S41O3S42!s_9\!s_&3!s_23O2S44O3S45!s_9^!s_&6!s_26O2S47O3S48!s_9`!s_&9!s_29O2S4:O3S4;!s_9c!s_&<!s_2<O2S4=O3S4>!s_9e!s_&?!s_2?O2S4@O3S4AQ1rQ!}M+!}D%E!}DY!#L6+!}A9EQ3GfA!}A8A!#I;-!|}$!|S%!{x%!{E%!zj%!z7%!y\%!y%%!xN%!ws%!w@%!ve%!v2%!uW537!uQO!uC;FQ3GfB!uC1!$Gx%B!uC-2!z;11Q!#3/,!s@3mO2Q3n!s>5pO2Q3q!s>5sO2Q3t!s>5vO2Q3w!s>5yO2Q3z!s>5|O2Q3}!s>4!|`$41!s>53O2Q44!s>56O2Q47!s>59O2Q4:!s>5<O2Q4=!s>5?O2Q4@!#9A$!#9#+xQ1;fH!zXQ!#M-<HQ3G!#uJ23!x,%D!#8e33K!#EY;4!x?<4!x?:4!x?:4!x?:4!x?:4!x?:4!x?:4!x?:4!x?:4!x?:4!x?:4!x?:4!x?:2FQ3:!x9N!wT,L!wT<5!wT<5!wT:5!wT:5!wT:5!wT:5!wT:5!wT:5!wT:5!wT:5!wT:5!wT:5!wT:5!wT;HQ!#{<1!wT>!#QI17!#Ai3!tA08!w[<8!w[:8!w[:8!w[:8!w[:8!w[:8!w[:8!w[:8!w[:8!w[:8!w[:8!w[:8!w[;JQ!#|51!w[?!sx/9!w:<9!w::9!w::9!w::9!w::9!w::9!w::9!w::9!w::9!w::9!w::9!w::9!w:;LQ!#}y1!w:<!{m2;!w:<<!w::<!w::<!w::<!w::<!w::<!w::<!w::<!w::<!w::<!w::<!w::<!w:;NQ!$#e1!w:=!sv/=!vv:=!vv:=!vv:=!vv:=!vv:=!vv:=!vv:=!vv:=!vv:=!vv:=!vv:=!vv;PQ!$%p1!vv:!#bB3!vv9@!vv:@!vv:@!vv:@!vv:@!vv:@!vv:@!vv:@!vv:@!vv:@!vv:@!vv;RQ3!#E\G!st0A!v\:A!v\:A!v\:A!v\:A!v\:A!v\:A!v\:A!v\:A!v\:A!v\:A!v\;T!#tK9!vZ2!zR1C!v\:D!v\:D!v\:D!v\:D!v\:D!v\:D!v\:D!v\:D!v\:D!v\:D!v\;U!#tg9O!z8=E!vB:E!vB:E!vB:E!vB:E!vB:E!vB:E!vB:E!vB:E!vB:E!vB:37!#u|7O!yv?G!vB:H!vB:H!vB:H!vB:H!vB:H!vB:H!vB:H!vB:H!vB:H!y^;{!#w<7!y\>I!v$:I!v$:I!v$:I!v$:I!v$:I!v$:I!v$:I!v$:I!yD;:!#xu5!yB@K!v$:L!v$:L!v$:L!v$:L!v$:L!v$:L!v$:L!v$:L!v$;<!#zV5!y$>M!uf:M!uf:M!uf:M!uf:M!uf:M!uf:M!uf:M!{j;}!#|\3!xf@O!uf:P!uf:P!uf:P!uf:P!uf:P!uf:P!uf:P!xN;?!#~b3!xL>Q!uL:Q!uL:Q!uL:Q!uL:Q!uL:Q!uL:Q!uL;0Q!$>W10!x2>S!uL:T!uL:T!uL:T!uL:T!uL:T!uL:T!uL;JQ!$@610!wp<U!u2:U!u2:U!u2:U!u2:U!u2:U!u2;2Q1;fl!#f&>!w\2W!u8:X!u8:X!u8:X!u8:X!u8:X!u8:1;fZf1O!u>$of1O2S4B!uA<!sw/Y!u#:Y!u#:Y!u#:Y!u#:Y!w9;4Q1;fp!ty%C!ty9!w:2[!ty:\!ty:\!ty:\!ty:\!vz=^!vz's!y:=!sr0]!tb:]!tb:]!tb:]!v];6Q1;ft!t\;!vX2_!t\:`!t\:`!t\:`!v@=b!v@'w!xA%D!te8!ss/a!tK:a!tK:a!v%;9Q1;fx!v%9!v#2c!tB:d!tB:d!ug=f!ug'{!ug%E!tK6!sq/e!t1:e!uM;=Q1;f|!uM7!uK2g!t$:h!u3=j!u3&p+01@!u6%F!t44!sr/i!tt;@!sl&A!tw5!tu2k!t]=n!t]-D!t]%G!sr1g018MS4HQ1]Q2AfmQ4H!$IF9!%97+n!#uu$!%Cv7n!#lq8rQ24!sK&4C!%2x5!%@%%!$I8$f~g018gS4I!tP;m!tP%~!tP$S4J!tS2m!$1144K!tV4B!tV4S4LQ1aQ!%E%1~!$@}$!$@x%Q!%D|1!%DY$!%DE$2!s8%:Q!%Cp'~!uv&:Q!%CD,!xE'!%CG0!tQ$!%CB&~!%CB$S4M!#5\&S4NO2S4OO2g019BS4P!v87p+02AQ1}p+02=!v<&QQ4Jp+029Q!sZ/4Q!sZ-1hQ2yp+01d!sZ&R!sZ%1`!sZ1R!sZ/CQ3G!wI&Q4JfzfiO7O7O7Q4IQ4KQ4Ofe!s1$LQ4N!w@'tf1Q!$7k$sQ2hQ1s!$zQ$!$85&2!sC$!%GF$s!s=,4!s=-!xR'sf5O2S4S!$-L,f5O2O3i2:1E!vk$:f1!sj,3!sj$S4TQ2iO3g01:N!s~$f0!s4$;nQ1r!t7%3g01<ES4U!sc$rQ3kf5O3Q!s6+20!s613m!s62p!s62s!s62v!s62y!s62|!s614!t>243!s626!s629!s62<!s62?f5!u[%_S4V!yv'!s$5!w2,tf6O!$2U-f6O2S4WO3!#45%!vB$6!sz$=<S4X!s8%Q!||0!%I^$i2;2H!%Ro$;!~K$!sg%sQ1tQ3kQ!$a>$v!sp%XS4YQ1:!~I$!tW$0Q1:f0!$7{/kO2S4ZO3i2<1b!sw$<g01>6S4[!tD$Z!sd$p+02TO4Q1;fv!sZ$fjO6!sT$;f7f0f6O7i2=1H!s9$=f0O1!x\06!x\2!s61p!s62s!s62v!s62y!s62|!s614!t>243!s626!s629!s62<!s62?!s6%!xW?!uc/7!uc2!s61p!s62s!s62v!s62y!s62|!s614!t>243!s626!s629!s62<!s62?!s6%!uc<!sN$!{:$vf8!{:18O2!{7-20f8O3Q!{2%2!s9%4!sd,y!#<G$!#96$!{2620!{2,Q!{,$!#:++!{2:20O2S4\O3!{,%Q!{$&\!s_,p+02U!{,%x!sU$fp!{,+9f0f8O7!{$73m!uA%!x3-!s61s!s62v!s62y!s62|!s6140!s623!s626!s629!s62<!s62?!s6%!x3=!uQ/9!uQ2!s61s!s62v!s62y!s62|!s6140!s623!s626!s629!s62<!s62?!s6%!uQ:!sL$!yv$xf:!z\1:!z\03mf:O!z\'3mQ!#6h/E!zV>3m!zV,fj!yR&;f0f:!yR:p!t7%!vo-!s61v!s62y!s62|!s6140!s623!s626!s629!s62<!s62?!s6%!vo;!u?/;!u?2!s61v!s62y!s62|!s6140!s623!s626!s629!s62<!s62?!s6%!u?8!sJ$!y-$zf<!y-1<!y-1!$}A$!y-&pQ!#4d1}!#4dA3p!y4-h!y4&=f0f<!y4:s!t=%!vc-!s61y!s62|!s6140!s623!s626!s629!s62<!s62?!s6%!vc9!u,/=!u,2!s61y!s62|!s6140!s623!s626!s629!s62<!s62?!s6%!u,6!sH$!x&$|f>!xh1>!xh1sf>O!xh+sQ!~p0F!xb?s!xb-f!xb&?f0f>!xb:v!t7%!vK-!s61|!s6140!s623!s626!s629!s62<!s62?!s6%V!xP@vf?!ts2!s61|!s6140!s623!s626!s629!s62<!s62?!s6%V!x>=~f@!x>1@!x>1vf@O!x>+vQ!~$1p+01B!~'Cv!xG-d!xG&Af0f@!xG:y!t@%!vB-@!vB2!s613!s626!s629!s62<!s62?!s6%V!x5>yfA!ta2A!ta2!s613!s626!s629!s62<!s62?!s6%V!w{:!#Tg$B!w~1B!w~1yfBO!w~+yQ!}>0G!wu?y!wu-!#L9$;fCf0fB!wu:|!t7%!v&-!s613!s626!s629!s62<!s62?!s6%V!wc<|fC!tO2!s613!s626!s629!s62<!s62?!s6%V!wQ<CfD!wQ1D!wQ1|fD!wQ,|Q!|Q5F!|QC|!wZ-`!wZ&Ef0fD!wZ940!t@%!uy-!s616!s629!s62<!s62?!s6%V!wH940fE!t=2!s616!s629!s62<!s62?!s6%V!w6:EfF!w61F!w6040fF!w6+40!w66H!w6B4!#ML,f^!w6&Gf0fF!w6:3!t@%!ug-!s619!s62<!s62?!s6%V!v|83fG!t'2!s619!s62<!s62?!s6%V!vj8GfH!vj1H!vj13fH!vj,3!vj6J!vjC3!vj-\!vj&If0fH!vj:6!t@%!uU-!s61<!s62?!s6%V!vX66fI!sq2!s61<!s62?!s6%V!vF6IfJ!vF1J!vF16fJ!vF,6!vF6L!vFC6!vF-Z!vF&Kf0fJ!vF:9!t@%!uC-!s61?!s6%V!v449fK!s_2!s61?!s6%V!uz4KfL!uz1L!uz19fL!uz,9!uz6N!uzC9!uz-X!uz&Mf0fL!uz:<!t@%!u1-L!u1,!sM/M!sM2M!sM&!tm0Mf!%%w0fN!uV1<fN!uV,<!uV6P!uVC<!uV-V!uV&Of0fN!uV:?!t@%V!uD0?fO!s;$!tI0Of!%'<0fP!u21?fP!u2,?!u26R!u2C?!u2-T!u2&Qf0fP!u21V!th3Qf!%+70fR!th%n010!s#%!se,n20!s<'2110!s3&!sF?1!sF31!sF~!sF~!sF~!sF~!sF'212:!sL$!#b0$sQ4T!#j]&>Rf4Q23Q3gf3f0O5!yh+f4g01@4!zI$3Q3gO3S4]O!#c10!#6y%5O2S4^!s8$0!#c6$4W!#b~&S4_!sT0n!sT%`Q!s>12Gf5O2Q4_p+022f5g01@QS4af5Q1uQ4]Q2jf0O!sI$`!~j%5Q!sD$2w!sD,S4bO2O6Q4^fwf5Q!s4'Sf6f5f1O2O6i2>4Hbig!v1$>!v1%n0112<00020101f0O1!vO'212<!sJ$!||+!#xCB3CO!&=:$1A\S4c!%:[%!%:M,f~O4!sG%C0S4d!%;$,2ds!sC,DCS4ef~Q2k!sD$Q1SO2S4fQ1S!#xw$4e!tH%g01EGS4g!s<,g01FOS4hp,1pO1g01GWS4iQ1D!%mK,2S4j!sX0H4S4k!sX%Q!sA2I:S4l!sA'!sn%V!sn-m!sS0J@S4n!tH+KFS4oO3Q!#z;+!#@q+!vg3p+01@!#|/\!se$!#|2:B!#|2?!sa%1!tm/fv!tl6A!xX8Q!xS7!tC$!$#R$!xQ3!sA/e!s3$Q!xE0!s9$p,1SQ!xC,!sM&h!wg4!s?&k!s?;!w~+m!s?2!wj&Q!we$!vh5B!vh;D!vhDB!vh1!x_/!vH;C!vH=C!vH/C!vH5C!vH6C!vH;C!vH;C!vH;C!vHDC!vH;E!vHDC!vH7Q!|#8D!|#aD!ts;F!tsDD!|#20!x4<E!x4=F!x4/F!x45F!x46F!x4;F!x4;F!x4;F!x4DF!v?;H!v?DF!x4;!v#7G!v#/G!v#5G!v#6G!v#;G!v#;G!v#;G!v#DG!v#;I!v#DG!v#5Q!{38H!{3aH!tq;J!tqDH!{35!wk6I!wk/J!wk5J!wk6J!wk;J!wk;J!wk;J!wkDJ!ux;L!uxDJ!wk9!tH%K!ub5K!ub6K!ub;K!ub;K!ub;K!ubDK!ub;M!ubDK!ub3Q!zM8L!zMaL!to;N!toDL!zM5!v4$M!wN5N!wN6N!wN;N!wN;N!wN;N!wNDN!u];P!u]DN!wN7!tF%O!uM6O!uM;O!uM;O!uM;O!uMDO!uM;Q!uMDO!uM1Q!ys8P!ysaP!tm;R!tmDP!ys:Q!w96R!w9;R!w9;R!w9;R!w9DR!uJ;T!uJDR!w95!tD%S!u7;S!u7;S!u7;S!u7DS!u7;U!u7DS!u7/Q!yH8T!yHaT!tk;V!tkDT!yH:U!v{;V!v{;V!v{;V!v{DV!u6;X!u6DV!v{3!tB%W!tt;W!tt;W!ttDW!tt;Y!ttDW!tt,!xo9X!xoaX!ti;Z!tiDX!xo:Y!v`;Z!v`;Z!v`DZ!tu;\!tuDZ!v`1!t@%[!tY;[!tYD[!tY;]!tYD[!tY'!x99\!x9a\!tg;^!tgD\!x9:]!vE;^!vED^!t\;`!t\D^!vE/!t>%_!t>D_!t>;a!t>D_!t>%!w[9`!w[a`!te;b!teD`!w[:a!v&Db!tC;d!tCDb!v&-!s{1c!s{;e!s{DcO1!v};d!v}ad!tc;f!tcDd!v}4!t&2e!t&;h!t&Df!ug'!sc5i!scDgO1!vJ9h!vJah!uF;j!taDh!vJ4!sl5k!slDjO1Q4I!uO6kp!#dY3S4p!t{$!&VM83CO3S4!&W&/3CO2S4!%m=$IQ3CO1S4s!u|6kO3S4t!v#9m!u9:S4u!u<,kO1O2S4vO2S4wO2S4xO2S4yO2S4zfYQ4IQ4qQ4yg01LNQ2pp+02@O2!s>$rQ4xg01N<S4{g01NYS4|!&8s$4}g01P7!s3&~O2S5!#pe$!&Y%$0Q2Xg01QVS51!s1%RhS52!sU%53O2S54Q4jO3S5!%lA&2XQ!sR'TBS56!sR$O2!&Zi/57!sS5UZS58!sS+V!sS-!yj$10g01W2S5:g01X@S5;g01YYS5<!sZ%1Q5;Q5<!s]'1S5=O3S5>!u=/[1S5?!sU$Q5?!t/-@!t\,1U!sF%!t|0A!sC'V!sC&!tl/BO2S5CO2S5DO2S5EO2S5FO2S5GO2S5H!u_2Q52Q1sg01\IS5If1Q1sQ5IQ4{Q4}Q2lg01]iS5J!w#&KQ1X!v1&S5LO2S5Mg01_ES5Ng01`dS5OQ2pg01b?S5P!t,$3Q5Lg01cRS5QQ1sQ2XQ!xb$dcS5RQ2kQ4~Q!sq%SO2Q5RQ5S!#|/'20001S5TO1S5UQ1[O5S5VO2Q2lQ5LQ5TO2O2S5W!u&2!sB$RO2S5XO2S5YQ5NQ!tf$Q!ta+4}Q!t\-!tT&4}O2S5ZQ2kQ5X!s4&[O2Q5ZQ5[!tb-101S5\O1S5]!tb&^O2S5_Q2lQ4|Q5_O1Q5\!tj%`Q2p!sa3a!s73b!sK6!#8x$!#De&!ww06Q!sD&!y&-!sK48!sK+V!sK35:!zY%!sH%1Q5=!sf0?!s>$!zO/!zL0!sC$!tH0!zI'!s@%!t=,!#6#-i2?3HK2pB112?f0Q5M!~3&!zO:Q!zJ$5WQ!vL5d!v8@d!v8Gd!v8Dd!v8:d!v8?d!v8<d!v8=!v1+4Y!t3$4!s+$!v4,f!#J[%5G!sR'i2@1zpB012@S5eQ5Hg01f<S5fQ55Q5GQ5H!s/'fQ57Q5F!s8$!s/%fQ59Q5E!s8$!s/%fQ5>Q5D!s8$!s/%fQ5@Q5C!s8$!s/%fQ5AQ5B!s8$AQ5Bg01fYQ1WQ1[g01g5p,2z!~s&g!w31=O2Q1[O3S5h!sd$gQ4I!tl%f<!s1$7Q5Ff:!s1$9Q5Ef8!s1$>Q5Df6!s1$@Q5Cf4!s1$AQ5Bf2f1O4!s$,S5ii2A2H!$0y$AQ5hQ5i!s2%p,4HINPO6i2B2H8!s;$Bi2C2H!$ej$Cf0O5!sQ%i2D2H!s2%D!s<+Ci2E2H4!s2$E!s<+Di2F2H!$+i$F!s<+Ei2G2H!$'@$G!s<+F!s+$=!s6+?S5j!v8'VO2g01h:S5k!s6$3Q5LQ!#5<%O6!{~95W!{b@W!{bGW!{bDW!{b:W!{b?W!{b<W!{bCeQ5Y!~lH!#6K6l!v0@l!v0Gl!v0Dl!v0:l!v0?l!v0<l!~lO5eQ!yK,^O2Q!yF+4}Q!#9x%!yF<`!v<@`!v<G`!v<D`!v<:`!v<?`!v<<`!yFFj!$3A%1!xu%!$37$!s:7!sQ:!z#>Q50Q!#=$7m!vj@m!vjGm!vjDm!vj:m!vj?m!vj<m!vjE2rQ4!$~-$?ep+02D!#Kb$4sQ4wg01iQ!#E9%!t?&g01k?S5n!#Jw$5oQ5n!#DJ%pO3S5q!u&'J!sG&rQ5KO3S5s!#Om$5qQ5!#I@$!#BF$rg01l^Q1D!&@#,!s%+4O!&]=-2S5tO2S5uQ5oO2Q1WQ5oQ5tO!#NE$!t#%!|D&p!uv$!t3$5u!%-?$Wf0!sS&!#<$$!sQ'K!sQ,2k!sJ&Q5p!t/&p!sZ0!%12$5rf0O6Q5of1O6i2H2E!sE%Hi2I2E!''8$If1f0O2n21!$>T$1012!yd&i2J1a!zD$JQ4s!%0O$tQ4vf5!s1$!#Mv0!sm$!#;4,Q1aQ4pQ4zO2eQ!#Ry7k!#RyN4w!x|'ei2K5Hrom!#:a$Ki2L4Hgr!s4%L!uD+0!uD3!#;#$i2M4Hag!sT%M!sT'01!sT;N3_!#<r%N!sSEO3_!#=1%O!sSEP3_!#=H%P!sSEQ3_!#=I%Q!sSER3_H!xW%R!sSES3_H!xx%S!sSET3_!#?6%T!sSEU2_!%/+$U!sREV3Hz!uV%V!zN=!ys,i2W4Hfr!v]%Wi2X3C2!#B5$X!xoEY3C2!xA%Y!t:=!sS'Z3C2!xA%Z!sSE[3C2!tb%[!sSE\3C2!ui%\!sSE]3C2!xA%]!sSE^3C2!xA%^!sSE_3C2!s3%_!sSE`3C19!s3$`!sSEa3C1!#FI$a!sSEb2C!t#%b!yCEc2C!s~%c!sREd2C!v%%d!sREe2C!w&%e!sREf4Hms!xZ%f!uTEg2R!sR%g!t$7123000i2h1epB212hi2i4Hf!#5%%ii2j2B!tg%j!se+!{D<k4HRI!s`%k!tgEl4Hms!sT%l!sTEm2!#6s%m!u==!sR'n2R!sR%n!sR?!ud%o4Hfr!uX%oi2p3HL!s3%p!ueEq3HX!sS%q!sSEr3H!vg&r!uc+!sS<s3HW!sS%s!v8C!s+$?!v^Et4HRI!sz%t!sTEu4Hms!sT%u!sTEv2m!sR%v!wbEw2R!sR%w!wbEx4Hfr!|Q%xi2y3HL!s3%y!w5Ez3HK!sS%z!sSE{4HRI!sT%{!sTE|4Hms!sT%|!wdH1!v4E}2R!sx%}!v4E~5Vlook!s5$~i305H!s5'30i312HW!s2$1i323HBSpB0132i333H1!t>$33i342!#=<$34i352!#<s$35o").
Qed.

End Walk.
End FXG.
