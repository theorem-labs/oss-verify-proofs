(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate InflHd6Rp to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6S/Infl6C.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
(* Modified by Theorem Labs, 2026-12. Use the shared updatewindow result and its frame rule. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.WindowUpdate Require Call.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateFast.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateArms.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInvKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateGarbBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateGarb.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInvLoop.
From Stdlib Require Import NArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import Callee6cp.                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.cks Require CkModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require CkZAgree.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From LinuxProcessSemantics.Riscv Require Import Instr.
From LinuxProcessSemantics.Riscv Require Import Decode.
From LinuxProcessSemantics.Riscv Require Import DecodeC.
From LinuxProcessSemantics.Riscv Require Import Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import CatExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import CatSim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import SeqExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import StoreOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInvRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInvApi.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateInvCall.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import HarnessKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import HarnessFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Callee6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import CalleeAny6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflAdlerExact.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import IS6P.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflCtx6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflArmLib6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflArmLib6bp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflNeed6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflArmLib6cp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflArmLib6dp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import UpdWin6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateRc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateCall.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import AdlerModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZChecksum.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflLoop6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import Callee6ip.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflA_Check2p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import Infl6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import Infl6Bp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require Import InflCallC.                     
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require Import InflWb0.                     
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InfcWb0.    
Import InflLv Infl6A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Infl6Cp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateHmBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflHdSp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflHd1p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflHdLoopp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflHd6Cp.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Transparent iadler32_upd UPDATE_CHECK_bytes.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.
Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section CallR.
  Variable v : icv.
  Hypothesis C : ictx v.
  Hypothesis MEMCPY : memcpy_run6p.
  Variable ROM : (word -> option byte) -> Prop.
  Hypothesis ROMok : forall M, rod6p_clear M -> ROM M.
  Hypothesis ADLER : adler32_any_run6p ROM.
  Hypothesis HLOOP : hloop_stmt.
  Hypothesis DISPATCH : dispatch_okc_stmt.
  Hypothesis ENTRYC : entryc_stmt.
  Hypothesis PADC : padc_stmt.
  Hypothesis RCC : rcc_stmt.
  Hypothesis ASKWB : askwb_stmt.
  Hypothesis CRC : crc32_run6pj ROM.

  Local Abbreviation NI := (cv_NI v). Local Abbreviation NO := (cv_NO v).
  Local Abbreviation WN := (cv_WN v). Local Abbreviation TOT0 := (cv_TOT0 v).

   
  Local Notation sL := Infl6Cp.sL.
  Local Notation cL := (Infl6Cp.cL v).
  Local Notation CCUR := (Infl6Cp.CCUR v).
  Local Notation CCUR_cLR := (Infl6Cp.CCUR_cLR v).
  Local Notation CMEM_of_LMEM' := (Infl6Cp.CMEM_of_LMEM' v).
  Local Notation sL_uwc := (Infl6Cp.sL_uwc v).
  Local Notation retv_rpad := (Infl6Cp.retv_rpad v).
  Local Notation leave_tail_eq := (Infl6Cp.leave_tail_eq v).
  Local Notation cL_pad := (Infl6Cp.cL_pad v).
  Local Notation cL_fields := (Infl6Cp.cL_fields v).
  Local Notation lv_tail := (Infl6Cp.lv_tail v C ROM ROMok ADLER CRC).
  Local Notation uw_enter6p := Infl6Cp.uw_enter6p.
  Local Notation sR_back := Infl6Cp.sR_back.
  Local Notation sL_back := Infl6Cp.sL_back.
  Local Notation uwc_fields := Infl6Cp.uwc_fields.
  Local Notation uwc_back := Infl6Cp.uwc_back.
  Local Notation srng_win := Infl6Cp.srng_win.
  Local Notation sL_pad := Infl6Cp.sL_pad.
  Local Notation sL_fields2 := Infl6Cp.sL_fields2.
  Local Notation sL_fields := Infl6Cp.sL_fields.
  Local Notation cR_pad := Infl6Cp.cR_pad.
  Local Notation W1Mp_wpad := Infl6Cp.W1Mp_wpad.

  Theorem inflate_call6h : forall s zc M (ans : option (blk * (Z -> Z))) hb hd,
    NI = zlength (zc_input zc) + IPAD -> NO = zc_avail_out zc -> TOT0 = zs_total_out (zc_strm zc) -> WN = arr_len (is_window s) ->
    UIc s -> InflateInvW.WCL s -> zcall_ok zc -> LXS s -> - 1 <= zs_msg (zc_strm zc) <= 27 -> 0 < cv_fa v -> 0 < cv_ff v ->
    CMEM v s (cpad (icall_of_zcall zc)) M ->
    getr (cv_R0 v) 2 = zw (cv_sp v) -> getr (cv_R0 v) 10 = zw (cv_ZP v) -> getr (cv_R0 v) 11 = zw (cv_flush v) ->
    cv_hd v <> 0 -> hctx6 v hb hd -> ZiHdKept.hfit hd -> hrep6 M (cv_hd v) hb hd ->
    snd (inflate_p ivar_16 ans s zc (cv_flush v)) = None ->
    let sf := fst (fst (inflate_p ivar_16 ans s zc (cv_flush v))) in
    let zf := snd (fst (inflate_p ivar_16 ans s zc (cv_flush v))) in
    let hd' := snd (snd (inf_loop_h ivar_16 (cv_flush v) (whd (wpad (W1M s (icall_of_zcall zc))) (cv_hd v), hd))) in
    exists R' M' (put' : Z) (sh : inflate_state),
      InflateHmBridge.brel (sh, zf) (sf, zf)
      /\ msteps DPSImg.psegsS (mkst (cv_R0 v) (Z_to_bv 64 pc6p_inflate) M s6p_rom) (mkst R' (getr (cv_R0 v) 1) M' s6p_rom)
      /\ getr R' 10 = zw (zr_rc zf) /\ getr R' 2 = zw (cv_sp v)
      /\ (forall rg : reg, In rg [1; 9; 18; 19; 20; 21; 22; 23; 24; 25; 8; 27; 26]%bv -> getr R' rg = getr (cv_R0 v) rg)
      /\ getr R' 3 = getr (cv_R0 v) 3 /\ getr R' 4 = getr (cv_R0 v) 4
      /\ 0 <= put' <= NO
      /\ (forall x, M x <> None -> M' x <> None)
      /\ (forall x : word,
            ~ (cv_sp v - INF_FRAME - INF_SCRATCH <= bv_unsigned x < cv_sp v) -> ~ (cv_S v <= bv_unsigned x < cv_S v + 7176) ->
            ~ (cv_ZP v <= bv_unsigned x < cv_ZP v + 112) -> ~ (cv_P0 v <= bv_unsigned x < cv_P0 v + put') ->
            ~ (WN <> 0 /\ cv_WB v <= bv_unsigned x < cv_WB v + WN) -> ~ hfp6 (cv_hd v) hb hd' (bv_unsigned x) ->    
            M' x = M x)
      /\ (exists cf, zf = zret_of_icall (cunpad cf) (zr_rc zf) /\ ic_next_out cf = put'
                     /\ CMEM v sh cf M' /\ LXS sh /\ (is_wbits sh = is_wbits s \/ is_wbits s = 0) /\ - 1 <= ic_msg cf <= 27 /\ CCUR cf)
      /\ hrep6 M' (cv_hd v) hb hd' /\ ZiHdKept.hrel hd hd'
      /\ is_length sh = is_length (w_s (fst (snd (inf_loop_h ivar_16 (cv_flush v) (whd (wpad (W1M s (icall_of_zcall zc))) (cv_hd v), hd))))).
  Proof.
    intros s zc M ans hb hd ENI ENO ETOT EWN HUI WCLs ZC HXS Hmsg HFA HFF HM G2 G10 G11 HH HC HF HR Hask. cbv zeta.
    pose proof HUI as (UR0 & SI0 & BS0 & CK0). pose proof UR0 as (SR0 & (Bb & Bh) & WS0).
    pose proof SR0 as SRx. unfold SRNGq in SRx. destruct SRx as (Smode & _).
    destruct HXS as (Lw & Lwb & Llv & Lfl & Lhd & Lbk & Lfg).
     
    let Tw := type of Lw in change (@id Prop Tw) in Lw. let Tf := type of Lfl in change (@id Prop Tf) in Lfl.
    assert (Hmode : HEAD <= is_mode s <= MEM).
    { unfold live_mode in Llv. unfold HEAD, MEM, SYNC, FLAGS, HCRC in *. clear - Smode Llv. lia. }
    assert (Hchk : inflateStateCheck s = false).
    { unfold inflateStateCheck. unfold HEAD, MEM, SYNC in *. apply Bool.orb_false_intro; apply Z.ltb_ge; clear - Hmode; lia. }
    assert (EIP : inflate_p ivar_16 ans s zc (cv_flush v)
                  = lvres ans (cv_flush v) (fst (inf_loop ivar_16 (cv_flush v) (W1M s (icall_of_zcall zc))))
                      (snd (inf_loop ivar_16 (cv_flush v) (W1M s (icall_of_zcall zc))))).
    { rewrite (inflate_p_W1M ivar_16 ans s zc (cv_flush v) Hchk). destruct (inf_loop ivar_16 (cv_flush v) (W1M s (icall_of_zcall zc))); reflexivity. }
    rewrite EIP in Hask |- *. clear EIP.
    set (c := icall_of_zcall zc) in *.
    assert (Ec : ic_avail_in c = NI - IPAD /\ ic_avail_out c = NO /\ ic_next_in c = 0 /\ ic_next_out c = 0 /\ ic_input c = arr_of_list (zc_input zc)
                 /\ ic_msg c = zs_msg (zc_strm zc)).
    { subst c. unfold icall_of_zcall. cbn. rewrite ENI, ENO. unfold zlength. repeat split; first [reflexivity | lia]. }
    destruct Ec as (Eai & Eao & Eni & Eno & Einp & Emsg).
     
    set (cp := cpad c) in *.
    assert (EaiP : ic_avail_in cp = NI - IPAD) by exact Eai.
    assert (EaoP : ic_avail_out cp = NO) by exact Eao.
    assert (EniP : ic_next_in cp = IPAD) by (change (ic_next_in cp) with (ic_next_in c + IPAD); rewrite Eni; reflexivity).
    assert (EnoP : ic_next_out cp = 0) by exact Eno.
    assert (EmsgP : ic_msg cp = zs_msg (zc_strm zc)) by exact Emsg.
    pose proof (s_entryM_fields s) as (Eh & Eb & Ew & Ewb & Ewbits & Ews).
     
    assert (HX1 : LX v (W1Mp s cp)).
    { unfold LX, W1Mp, W1M. cbn [w_s w_c w_r wset_r irset_in ir_in ir_ret ir_out ir_left].
      assert (Em : is_mode (s_entryM s) = (if is_mode s =? TYPE then TYPEDO else is_mode s)) by (unfold s_entryM; destruct (is_mode s =? TYPE); [destruct s|]; reflexivity).
      assert (Ef : is_flags (s_entryM s) = is_flags s /\ is_wrap (s_entryM s) = is_wrap s /\ is_havedict (s_entryM s) = is_havedict s)
        by (unfold s_entryM; destruct (is_mode s =? TYPE); [destruct s|]; repeat split; reflexivity).
      destruct Ef as (Ef & Ewr & Ehd). rewrite Ewr, Ewbits, Em, Ef, Ehd, EmsgP.
      split; [exact Lw|]. split.
      { split; [destruct Lwb as [[E EM]|E];
                [left; split; [exact E| destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|_];
                                        [exfalso; clear - EM ET; unfold HEAD, BAD, TYPE in *; lia| exact EM]]
                | right; exact E]|]. rewrite EWN. revert WS0.
        destruct (is_window_blk s) eqn:EB0; intros (WL0 & _); [right; split; [| exact WL0] | left; exact WL0].
        destruct Lwb as [[E _]|E]; [exfalso | clear - E; lia].
        assert (Lwnz : is_wrap s <> 0) by (destruct Lw as [[Lw15 | (_ & Lwb8)] | Lwg]; [clear - Lw15; lia | clear - Lwb8 E; lia | clear - Lwg; lia]).
        pose proof (InfcWb0.win0 s WCLs Lwnz E) as X0. rewrite EB0 in X0. discriminate X0. }
      split.
      { destruct (Z.eqb_spec (is_mode s) TYPE); [unfold live_mode, TYPEDO, FLAGS, HCRC, SYNC; lia | exact Llv]. }
      split.
      { destruct Lfl as [F0 | [(F1 & FM) | [Fr | Fg]]]; [left; exact F0 | right; left | right; right; left; exact Fr | right; right; right; exact Fg].
        split; [exact F1|]. split; [| reflexivity].
        destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|NT]; [exfalso; rewrite ET in FM; unfold TYPE, HEAD, BAD in FM; lia | exact FM]. }
      split; [rewrite EaiP; lia|]. split; [unfold Z_OK; lia|]. split; [exact Hmsg|]. split; [exact Lhd|].
      assert (Ebk : is_back (s_entryM s) = is_back s) by (unfold s_entryM; destruct (is_mode s =? TYPE); [destruct s|]; reflexivity).
      rewrite Ebk. split.
      { destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|NT]; [unfold bk_ok, TYPEDO, LENEXT, DIST; split; intros; exfalso; lia | exact Lbk]. }
       
      destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|NT]; intros EF; [exfalso; revert EF; unfold TYPEDO, FLAGS; clear; lia | exact (Lfg EF)]. }
    pose proof (ic_I0 _ C) as CI0. pose proof (ic_P0 _ C) as CP0.
    assert (Hn4 : zlength (zc_input zc) + IPAD < 2 ^ 32) by (clear - CI0 ENI; lia).
    pose proof (ENTRYC s zc HUI ZC Hn4 WCLs) as PI. rewrite <- ENI, <- ENO, <- ETOT, <- EWN in PI. change (icall_of_zcall zc) with c in PI.
    rewrite <- W1Mp_wpad in PI. change (cpad c) with cp in PI.
    pose proof (call_loop_h v C HLOOP s cp M hb hd HM Hmode Bb ltac:(clear - Bb Bh; pose proof (Z.pow_lt_mono_r 2 (is_bits s) 64); lia) EaiP EaoP EniP EnoP HFA HFF G2 G10 G11 HX1 PI HH HC HF HR) as L.
    pose proof (inf_loop_exitc ivar_16 (cv_flush v) NI NO WN TOT0 ltac:(lia) ltac:(lia) DISPATCH _ PI) as X.
    cbv zeta in X.
     
    change (W1Mp s cp) with (wpad (W1M s c)) in X, L.
    

    apply (exitc_pad PADC) in X.
    assert (H0' : is_head (w_s (snd (inf_loop ivar_16 (cv_flush v) (W1M s c)))) = 0)
      by (destruct X as (LRx & _); destruct LRx as (SRx & _); exact (sr_head0 _ SRx)).
    pose proof (hdl_loop_rel (cv_flush v) (W1M s c) (cv_hd v) hd H0') as (EST & L0 & EL0 & RL0).
    pose proof (nd_tin_wrap ivar_16 (cv_flush v) (W1M s c)) as NDW.
    destruct (inf_loop ivar_16 (cv_flush v) (W1M s c)) as [stop [s' c0' r0']] eqn:EQL.
    destruct (inf_loop_h ivar_16 (cv_flush v) (whd (wpad (W1M s c)) (cv_hd v), hd)) as [stoph [u' hd']] eqn:EQH.
    cbn [fst snd w_s w_c w_r] in X, L, EST, EL0, RL0, H0', NDW |- *. subst stoph.
    rewrite wpad_mkW in X.
    destruct L as (R2 & M2 & Hms2 & (HLP & Hhh & HRh & HKh) & Hg2 & HE2).
    cbn [fst snd] in HLP, Hhh, HRh, HKh, HE2.
    rewrite EL0 in HLP.
    rewrite (lfix_wpadS stop (InflateHmBridge.wl (mkW s' c0' r0') L0) NDW) in HLP.
    change (wpad (InflateHmBridge.wl (mkW s' c0' r0') L0)) with (mkW (iset_length s' L0) (cpad c0') (rpad r0')) in HLP.
    change (ir_put (w_r u')) with (ir_put (w_r (whd u' 0))) in HE2. rewrite EL0, wr_wpadS in HE2.
    change (ir_put (w_r (wpad (InflateHmBridge.wl (mkW s' c0' r0') L0)))) with (ir_put (rpad r0')) in HE2.
    set (s1 := iset_length s' L0) in *.
    assert (LR : LRNGq NI NO WN TOT0 (mkW s1 (cpad c0') (rpad r0'))).
    { destruct X as (LRx & _). destruct RL0 as [EL | (D & LL)].
      - subst s1. rewrite EL, iset_length_self. exact LRx.
      - exact (LRNGq_len _ _ _ _ s' (cpad c0') (rpad r0') L0 LL LRx). }
    assert (Hask1 : snd (lvres ans (cv_flush v) stop (mkW s1 c0' r0')) = None).
    { rewrite <- Hask. change (mkW s1 c0' r0') with (InflateHmBridge.wl (mkW s' c0' r0') L0). rewrite lvres_len. reflexivity. }
    set (c' := cpad c0') in *. set (r' := rpad r0') in *.
    assert (GOAL1 : exists R' M',
      msteps DPSImg.psegsS (mkst (cv_R0 v) (Z_to_bv 64 pc6p_inflate) M s6p_rom) (mkst R' (getr (cv_R0 v) 1) M' s6p_rom)
      /\ getr R' 10 = zw (zr_rc (snd (fst (lvres ans (cv_flush v) stop (mkW s1 c0' r0'))))) /\ getr R' 2 = zw (cv_sp v)
      /\ (forall rg : reg, In rg [1; 9; 18; 19; 20; 21; 22; 23; 24; 25; 8; 27; 26]%bv -> getr R' rg = getr (cv_R0 v) rg)
      /\ getr R' 3 = getr (cv_R0 v) 3 /\ getr R' 4 = getr (cv_R0 v) 4
      /\ 0 <= ir_put r' <= NO
      /\ (forall x, M2 x <> None -> M' x <> None)
      /\ (forall x : word,
            ~ (cv_sp v - INF_FRAME - INF_SCRATCH <= bv_unsigned x < cv_sp v) -> ~ (cv_S v <= bv_unsigned x < cv_S v + 7176) ->
            ~ (cv_ZP v <= bv_unsigned x < cv_ZP v + 112) -> ~ (cv_P0 v <= bv_unsigned x < cv_P0 v + ir_put r') ->
            ~ (WN <> 0 /\ cv_WB v <= bv_unsigned x < cv_WB v + WN) ->
            M' x = M2 x)
      /\ (exists cf, snd (fst (lvres ans (cv_flush v) stop (mkW s1 c0' r0')))
                     = zret_of_icall (cunpad cf) (zr_rc (snd (fst (lvres ans (cv_flush v) stop (mkW s1 c0' r0')))))
                     /\ ic_next_out cf = ir_put r'
                     /\ CMEM v (fst (fst (lvres ans (cv_flush v) stop (mkW s1 c0' r0')))) cf M'
                     /\ LXS (fst (fst (lvres ans (cv_flush v) stop (mkW s1 c0' r0'))))
                     /\ (is_wbits (fst (fst (lvres ans (cv_flush v) stop (mkW s1 c0' r0')))) = is_wbits s \/ is_wbits s = 0)
                     /\ - 1 <= ic_msg cf <= 27 /\ CCUR cf)).
    { clear Hask X EQL EQH EL0 RL0 HKh HRh Hhh HE2 Hg2 HC HF HR HH. rename Hask1 into Hask. clearbody s1. unfold lvres in Hask |- *.
      pose proof LR as LR'. apply LRNGq_iff in LR'. destruct LR' as (SR & CIv & RIv & WI & CR).
      pose proof RIv as RIx. open_rinv RIx.
      destruct stop as [|rc].
      -  
        destruct HLP as (HM2 & HX2 & SB2 & HRL2).
        assert (SBw : is_wbits s1 = is_wbits s \/ is_wbits s = 0)
          by (pose proof (same_blocks_wbits _ _ SB2) as SBw0; unfold wpad, W1M in SBw0; cbn [w_s] in SBw0;
              destruct SBw0 as [SBw0|SBw0]; [right; rewrite <- Ewbits; exact SBw0 | left; rewrite SBw0; exact Ewbits]).
        pose proof HX2 as HX2'. open_lx HX2'.
        pose proof SR as SRy. unfold SRNGq in SRy.
        destruct SRy as (Smode' & Slast' & Swrap' & Shd' & Sflags' & Sdmax' & Scheck' & Stotal' & Swbits' & Swsize' & _).
        assert (Hmode' : HEAD <= is_mode s1 <= MEM).
        { unfold live_mode in Xlive. unfold HEAD, MEM, SYNC, FLAGS, HCRC in *. clear - Smode' Xlive. lia. }
        unfold WINV in WI. destruct WI as (WL & WP & WNiff & Wsz).
        pose proof (ic_WB _ C) as CWB.
        assert (Hws : is_wsize s1 = 0 \/ is_wsize s1 = WN) by (clear - Wsz CWB; lia).
        assert (Hput : 0 <= ir_put r' <= NO) by (clear - Rpt0 Rpl Rlf0; lia).
        pose proof (cR_fields c' r') as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11).
        pose proof (sR_fields s1 r') as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12 & Y13 & Y14 & Y15).
        assert (Hfl : is_wrap s1 = 5 -> is_flags s1 = 0 \/ ir_out r' = ir_left r').
        { intros Hw5. destruct Xflags as [F0 | [(F1 & FM & FO) | [(_ & Fr) | (Fg & _)]]];
          [left; exact F0 | right; exact FO | exfalso; rewrite Hw5 in Fr; discriminate Fr | exfalso; clear - Hw5 Fg; lia]. }
        assert (Xw3 : is_wrap s1 = 5 \/ is_wrap s1 = 1 \/ is_wrap s1 = 0 \/ is_wrap s1 = 2 \/ is_wrap s1 = 3 \/ is_wrap s1 = 6 \/ is_wrap s1 = 7)
          by (destruct Xwrap as [[[E|E]|[E _]] | [E|[E|[E|E]]]]; [left | right; left | right; right; left | right; right; right; left | right; right; right; right; left
               | right; right; right; right; right; left | right; right; right; right; right; right]; exact E).
        assert (Hflr : - 2 ^ 31 <= is_flags s1 < 2 ^ 31)
          by (destruct Xflags as [F0 | [(F1 & _ & _) | [(F1 & _) | (_ & Fg)]]]; [rewrite F0; clear; lia | rewrite F1; clear; lia | rewrite F1; clear; lia | exact Fg]).
        let Tx := type of Xw3 in change (@id Prop Tx) in Xw3.    
        assert (Bout : 0 <= ir_out r' - ir_left r' < 2 ^ 32) by (clear - Rout Routp Rpt0 Rpl Rlf0 CP0; lia).
        assert (Hout : 0 <= ir_out r' - ir_left r' <= ir_put r' /\ ir_out r' - ir_left r' < 2 ^ 31) by (clear - Rout Routp Rpt0 Rpl Rlf0 CP0; lia).
         
        assert (Xin0 : ir_in r0' = NI - IPAD) by (unfold r', rpad in Xin; cbn in Xin; clear - Xin; lia).    
        pose proof (cR_fields c0' r0') as (Q01 & _ & Q03 & Q04 & _ & Q06 & _).
         
        destruct (lv_tail s1 c' r' R2 M2 HM2 HRL2 RIv CIv Xin Xw3 Hfl Hmode' Rbits Slast' Stotal' Scheck' Xret Hflr Hws)
          as (R3 & M3 & Hms3 & HM3 & A2 & A3 & A4 & A25 & QT & QF & Hg3 & HE3).
        unfold inf_leave_p in Hask |- *. rewrite RESTORE_eq in Hask |- *. cbn [w_s w_c w_r] in Hask |- *.
        rewrite (needv_leave_need v (sR s1 r0') (cR c0' r0') r0' Q04) in Hask |- *.
        change (sR s1 r0') with (sR s1 r') in Hask |- *.
        change (needv v (sR s1 r') r0') with (needv v (sR s1 r') r') in Hask |- *.
        assert (EN0 : needv v (sR s1 r') r' = needv v s1 r') by (unfold needv; rewrite Y3, Y11; reflexivity).
        rewrite EN0 in Hask |- *.
        pose proof (sL_fields (sR s1 r') (cR c' r') r') as (Fb & Fl & Fm & Fw & Fwb & Ff & Fhd & Fwin & Fblk & Fws).
        pose proof (sL_fields2 (sR s1 r') (cR c' r') r') as (Fwh & Fwn & Flens & Fwork & Fcodes & Fhold).
        pose proof (cL_fields (sR s1 r') (cR c' r') r') as (K1 & K2 & K3 & K4 & K5 & K6 & K7).
         
        assert (ELT : forall s5,
                      leave_tail (cv_flush v) s5 (cR c0' r0') r0'
                      = (sL s5 (cR c' r') r', zret_of_icall (cunpad (cL s5 (cR c' r') r')) (retv v (cv_flush v) r'))).
        { intros s5. subst c' r'. rewrite cR_pad, sL_pad, cL_pad, zret_cunpad, retv_rpad.
          exact (leave_tail_eq (cv_flush v) s5 (cR c0' r0') r0' Q01 Q04 Q03 Xin0 Bout). }
        set (sX := sL (sR s1 r') (cR c' r') r') in *. set (cX := cL (sR s1 r') (cR c' r') r') in *.
        destruct (needv v s1 r') eqn:EN.
        +  
          rewrite Y15 in Hask |- *.
          destruct (is_window_blk s1) as [wb|] eqn:EWB; [| exfalso; discriminate Hask].
          cbn [fst snd].
          assert (HWN : WN <> 0) by (intros E; pose proof (proj1 WNiff E) as X; rewrite ?EWB in X; discriminate X).
          assert (HWNe' : WN = uw_ws (sR s1 r')) by (unfold uw_ws; rewrite Y6; destruct WP as [E|E]; [exfalso; exact (HWN E) | exact E]).
          destruct (QT eq_refl) as (T10 & T11 & T12 & T1 & T18 & T8 & T9 & T20 & T24 & T19).
          pose proof (ic_nofast _ C) as Cnofast.
          destruct (uw_enter6p v C sX cX r' R3 M3 (cv_P0 v + ir_put r') (ir_out r' - ir_left r') HM3 Hput HWN
                      T10 T11 T12 T1 ltac:(unfold INF_FRAME; exact A2)
                      ltac:(clear - CP0 Hput; lia) ltac:(clear - Hout; lia))
            as (R4 & M4 & Hms4 & JUW4 & Hfr4 & HM4 & AG4 & Hg4).
          assert (HX3 : LX v (mkW sX cX r')).
          { unfold LX. cbn [w_s w_c w_r]. rewrite Fm, Fw, Fwb, Ff, Fhd, K3, Y3, Y5, Y6, Y7, Y8, Q10. subst sX. rewrite sL_back, sR_back. exact HX2. }
          pose proof (srng_win s1 SR) as (Wsz2 & Wwh & Wwn & Wle & Weq).
          pose proof CIv as CIx. unfold CINV in CIx. destruct CIx as (_ & Col' & _ & _ & _ & _ & _ & _ & _ & Coutb & _).
          assert (HWNe : WN = uw_ws sX) by (unfold uw_ws in *; rewrite Fwb; exact HWNe').
          assert (HWK : 1 <= is_wbits sX <= 23)    
            by (rewrite Fwb, Y6; pose proof HX2 as X; unfold LX in X; cbn [w_s] in X;
                destruct X as (_ & (Wr & [E | (E & _)]) & _); [exfalso; exact (HWN E) | clear - Wr E; lia]).
          destruct (uw_all6p v C MEMCPY sX cX r' R4 M4 (cv_P0 v + ir_put r') (ir_out r' - ir_left r') _ _ _ _ _ HWNe HWK HM4 HX3 Hput
                      ltac:(rewrite Fwin, Y14, WL; reflexivity) ltac:(rewrite Fws, Y11; exact Hws)
                      ltac:(rewrite Fwn, Fws, Y13, Y11; clear - Wwn Wle; split; [lia | intros E; apply (Wle E)])
                      ltac:(rewrite Fwh, Fws, Y12, Y11; clear - Wwh Wle; split; [lia | intros E; apply (Wle E)])
                      ltac:(rewrite Fws, Fwh, Fwn, Y11, Y12, Y13; exact Weq) ltac:(clear - Hout; lia) ltac:(clear - Hout; lia)
                      ltac:(rewrite K7, Q6; exact Coutb) eq_refl JUW4)
            as (R5 & M5 & Hms5 & B10 & B8 & B9 & B18 & B19 & B20 & B2 & Hfr5 & Updated).
            destruct (WindowUpdate.Call.direct Updated) as (HM5 & UWFR5).
          rewrite K7, Q6 in HM5.
          set (s5 := uwc sX (ic_outbuf c') (ir_put r') (ir_out r' - ir_left r')) in *.
          

          rewrite T18, zw_u in B19. rewrite T9, zw_u in B18. rewrite T8, zw_u in B9.
          destruct (lv_R0 v C (ir_left r') R5 M5 (lm_fr _ _ _ HM5) ltac:(clear - Rlf0 Rpl Rpt0 CP0; lia) ltac:(unfold INF_FRAME in B2; exact B2) B10 B19)
            as (R6 & Hms6 & C1 & C11 & Hfr6).
          destruct (lv_ret v C r' R6 M5 RIv Xret ltac:(rewrite (Hfr6 (2%bv : reg) eq_refl); unfold INF_FRAME in B2; exact B2) C11
                      ltac:(rewrite (Hfr6 (21%bv : reg) eq_refl), (Hfr5 (21%bv : reg) eq_refl), (Hfr4 (21%bv : reg) eq_refl); exact T20)
                      ltac:(rewrite (Hfr6 (18%bv : reg) eq_refl); exact B18)
                      ltac:(rewrite (Hfr6 (25%bv : reg) eq_refl), (Hfr5 (25%bv : reg) eq_refl), (Hfr4 (25%bv : reg) eq_refl); exact T24) C1
                      ltac:(rewrite (Hfr6 (9%bv : reg) eq_refl), B9; first [reflexivity | symmetry; apply zw_mod | apply zw_mod]))
            as (R7 & Hms7 & D20 & D2 & Hfr7).
          destruct (epi_run v C R7 M5 (retv v (cv_flush v) r') (lm_fr _ _ _ HM5) ltac:(unfold INF_FRAME; exact D2) D20) as (R' & Hms8 & A10 & A2' & Asv & A3' & A4').
           
          rewrite Q06, Q03, Q04 in |- *.
          change (ic_outbuf c0') with (ic_outbuf c') in |- *. change (ir_put r0') with (ir_put r') in |- *.
          change (ir_out r0') with (ir_out r') in |- *. change (ir_left r0') with (ir_left r') in |- *.
          rewrite (wrap32_id (ir_out r' - ir_left r')) by (clear - Bout; lia).
          rewrite (uw_core_eq (sR s1 r') (ic_outbuf c') (ir_put r') (ir_out r' - ir_left r') ltac:(rewrite Y6; destruct (proj1 Xwbits); lia) ltac:(rewrite Y11, <- HWNe'; exact Hws)
                     ltac:(rewrite Y13, Y11; clear - Wwn Wle; split; [lia | intros E; apply (Wle E)])
                     ltac:(rewrite Y12, Y11; clear - Wwh Wle; split; [lia | intros E; apply (Wle E)])
                     ltac:(clear - Hout; lia)).
          pose proof (uwc_fields (sR s1 r') (ic_outbuf c') (ir_put r') (ir_out r' - ir_left r')) as U. cbv zeta in U.
          destruct U as (U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & U9 & U10 & U11).
          rewrite (ELT _).
          destruct (sL_uwc (sR s1 r') (cR c' r') r' (ic_outbuf c') (ir_put r') (ir_out r' - ir_left r')) as [EsU EcU].
          rewrite EsU, EcU. fold sX cX. fold s5.
          cbn [fst snd zret_of_icall zr_rc].
          exists R', M5.
          split.
          { eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4|].
            eapply msteps_trans; [exact Hms5|]. eapply msteps_trans; [exact Hms6|]. eapply msteps_trans; [exact Hms7 | exact Hms8]. }
          split; [exact A10|]. split; [exact A2'|]. split; [exact Asv|].
          split; [rewrite A3', (Hfr7 (3%bv : reg) eq_refl), (Hfr6 (3%bv : reg) eq_refl), (Hfr5 (3%bv : reg) eq_refl), (Hfr4 (3%bv : reg) eq_refl); exact A3|].
          split; [rewrite A4', (Hfr7 (4%bv : reg) eq_refl), (Hfr6 (4%bv : reg) eq_refl), (Hfr5 (4%bv : reg) eq_refl), (Hfr4 (4%bv : reg) eq_refl); exact A4|].
          split; [exact Hput|].
          destruct UWFR5 as [Ug5 UE5].
          split; [intros x Hx; apply Ug5, Hg4, Hg3; exact Hx|].
          split.
          { intros x N1 N2 N3 N4 N5.
            pose proof (ic_S _ C) as CS. pose proof (ic_ZP _ C) as CZP. pose proof (ic_sp _ C) as Csp. pose proof (u64_range x).
            unfold INF_FRAME, INF_SCRATCH in *.
            rewrite (UE5 x); [| clear - N1; lia | exact N2 | clear - N5 HWN; intros X; apply N5; split; [exact HWN | exact X]].
            rewrite (AG4 x); [| unfold SCR, INF_FRAME, INF_SCRATCH; intros [Hin|Hin]; [cbn in Hin; clear - N1 Hin; lia | exact Hin]].
            rewrite (HE3 x N1 N2 N3). reflexivity. }
          exists cX.
          split; [reflexivity|]. split; [subst cX; rewrite K1; exact Q3|].
          split; [apply (CMEM_of_LMEM' _ _ r' _ HM5); subst cX; rewrite K1, Q3; reflexivity|].
          pose proof (uwc_fields sX (ic_outbuf c') (ir_put r') (ir_out r' - ir_left r')) as W. cbv zeta in W. fold s5 in W.
          destruct W as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11).
          split; [| split; [rewrite W6, Fwb, Y6; exact SBw | split; [subst cX; rewrite K3, Q10; exact Xmsg | subst cX; apply CCUR_cLR; [exact CIv | exact RIv]]]].
          unfold LXS. rewrite W3, W5, W6, W7, W8. subst sX. rewrite Fm, Fw, Fwb, Ff, Fhd, Y3, Y5, Y6, Y7, Y8.
          split; [exact Xwrap|]. split; [exact (lxs_wb_of _ SR Xwrap Xlive (proj1 Xwbits))|]. split; [exact Xlive|].
          split; [destruct Xflags as [F0 | [(F1 & FM & FO) | [Fr | Fg]]]; [left; exact F0 | right; left; split; [exact F1 | exact FM] | right; right; left; exact Fr | right; right; right; exact Fg]|].
          split; [exact Xhd|]. try subst s5. rewrite ?uwc_back, ?sL_back, ?sR_back. split; [exact Xbk | exact Xfg].
        +  
          cbn [fst snd].
          destruct (epi_run v C R3 M3 (retv v (cv_flush v) r') (lm_fr _ _ _ HM3) ltac:(unfold INF_FRAME; exact A2) (QF eq_refl)) as (R' & Hms4 & A10 & A2' & Asv & A3' & A4').
          rewrite (ELT _).
          fold sX cX. cbn [fst snd zret_of_icall zr_rc].
          exists R', M3.
          split; [eapply msteps_trans; [exact Hms2 | eapply msteps_trans; [exact Hms3 | exact Hms4]]|].
          split; [exact A10|]. split; [exact A2'|]. split; [exact Asv|].
          split; [rewrite A3'; exact A3|]. split; [rewrite A4'; exact A4|].
          split; [exact Hput|].
          split; [intros x Hx; apply Hg3; exact Hx|].
          split.
          { intros x N1 N2 N3 N4 N5. rewrite (HE3 x N1 N2 N3). reflexivity. }
          exists cX.
          split; [reflexivity|]. split; [subst cX; rewrite K1; exact Q3|].
          split; [apply (CMEM_of_LMEM' _ _ r' _ HM3); subst cX; rewrite K1, Q3; reflexivity|].
          split; [| split; [rewrite Fwb, Y6; exact SBw | split; [subst cX; rewrite K3, Q10; exact Xmsg | subst cX; apply CCUR_cLR; [exact CIv | exact RIv]]]].
          unfold LXS. subst sX. rewrite Fw, Fwb, Fm, Ff, Fhd, Y3, Y5, Y6, Y7, Y8.
          split; [exact Xwrap|]. split; [exact (lxs_wb_of _ SR Xwrap Xlive (proj1 Xwbits))|]. split; [exact Xlive|].
          split; [destruct Xflags as [F0 | [(F1 & FM & FO) | [Fr | Fg]]]; [left; exact F0 | right; left; split; [exact F1 | exact FM] | right; right; left; exact Fr | right; right; right; exact Fg]|].
          split; [exact Xhd|]. try subst s5. rewrite ?uwc_back, ?sL_back, ?sR_back. split; [exact Xbk | exact Xfg].
      -  
        destruct HLP as (HM2 & HX2 & SB2 & (HRR & Hrc & Hrcr & Hput2)). destruct HRR as (P2 & P20 & P3 & P4). unfold INF_FRAME in P2.
        cbn [fst snd].
        destruct (epi_run v C R2 M2 rc (lm_fr _ _ _ HM2) ltac:(unfold INF_FRAME; exact P2) P20) as (R' & Hms3 & A10 & A2 & Asv & A3 & A4).
        exists R', M2.
        split; [eapply msteps_trans; [exact Hms2 | exact Hms3]|].
        split; [exact A10|]. split; [exact A2|]. split; [exact Asv|]. split; [rewrite A3; exact P3|]. split; [rewrite A4; exact P4|].
        split; [clear - Rpt0 Rpl Rlf0; lia|].
        split; [intros x Hx; exact Hx|].
        split; [intros x N1 N2 N3 N4 N5; reflexivity|].
        exists c'.
        split; [unfold c'; rewrite zret_cunpad; reflexivity|].
        split; [exact Hput2|].
        split; [exact (CMEM_of_LMEM' s1 c' r' M2 HM2 (eq_sym Hput2))|].
        pose proof HX2 as HX2'. open_lx HX2'.
        split.
        { unfold LXS. split; [exact Xwrap|]. split; [exact (lxs_wb_of _ SR Xwrap Xlive (proj1 Xwbits))|]. split; [exact Xlive|].
          split; [destruct Xflags as [F0 | [(F1 & FM & FO) | [Fr | Fg]]]; [left; exact F0 | right; left; split; [exact F1 | exact FM] | right; right; left; exact Fr | right; right; right; exact Fg]|].
          split; [exact Xhd|]. split; [exact Xbk | exact Xfg]. }
        split.
        { pose proof (same_blocks_wbits _ _ SB2) as SBw0; unfold wpad, W1M in SBw0; cbn [w_s] in SBw0.
          cbn [w_s]. destruct SBw0 as [SBw0|SBw0]; [right; rewrite <- Ewbits; exact SBw0 | left; rewrite SBw0; exact Ewbits]. }
        split; [exact Xmsg|].
        destruct CIv as (_ & _ & Cni & Cai & Cnia & Cno & Cao & Cnoa & _ & Cob).
        unfold CCUR. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
        intros i Hi. apply Cob. lia.
    }
    destruct GOAL1 as (R' & M' & Hms' & A10 & A2 & Akeep & A3 & A4 & Hput' & Hg' & HE' & POST).
    pose proof (lvres_len ans (cv_flush v) stop (mkW s' c0' r0') L0) as ELV.
    change (InflateHmBridge.wl (mkW s' c0' r0') L0) with (mkW s1 c0' r0') in ELV.
    rewrite ELV in A10, POST. cbn [fst snd] in A10, POST.
    pose proof (hctx6_hrel v hb hd hd' M2 HC HKh HRh) as HC'.
    exists R', M', (ir_put r'), (iset_length (fst (fst (lvres ans (cv_flush v) stop (mkW s' c0' r0')))) L0).
    split.
    { apply InflateHmBridge.brel_len. pose proof (lvres_length ans (cv_flush v) stop (mkW s' c0' r0')) as LEN. cbn [w_s] in LEN.
      destruct RL0 as [EL | (D & LL)].
      - left. rewrite LEN. exact EL.
      - right. split; [| exact LL]. apply InflateHmBridge.dead_live.
        destruct (lvres_mode ans (cv_flush v) stop (mkW s' c0' r0')) as [Em | Em]; rewrite Em; [exact D | reflexivity]. }
    split; [exact Hms'|]. split; [exact A10|]. split; [exact A2|]. split; [exact Akeep|]. split; [exact A3|]. split; [exact A4|].
    split; [exact Hput'|].
    split; [intros x Hx; apply Hg', Hg2, Hx|].
    split.
    { intros x N1 N2 N3 N4 N5 N6. rewrite (HE' x N1 N2 N3 N4 N5). exact (HE2 x N1 N2 N3 N4 N6). }
    split; [exact POST|].
    split; [| split; [exact HKh|]].
    { exact (hrep6_frame6 v hb hd' M2 M' (ir_put r') HC' HRh Hg' HE' Hput'). }
     
    rewrite InflateHmBridge.is_length_len. symmetry.
    change (is_length (w_s u')) with (is_length (w_s (whd u' 0))). rewrite EL0, ws_wpadS.    
    change (is_length (iset_length s' L0) = L0). apply InflateHmBridge.is_length_len.
  Qed.
End CallR.
End FXG.
